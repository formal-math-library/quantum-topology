/-
One half of two cut balls stacked along a common disc.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.CutBall
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.SeamModels

/-!
# A cut ball over a seam

A cut ball whose surface holds a disc `κ`, closed up along seams in its rim, becomes a cylinder
over the lift of that disc.  The two edges of a seam lift to the opposite rims of the curve of the
seam, at one place, and each disc of such a curve becomes a square standing on that edge.

## Main definitions

* `BorderedFloer.Gluing.IsSeamDisc`: a disc with seams in a space.
* `BorderedFloer.Gluing.IsSeamLift`: its lift to a cut ball.
* `BorderedFloer.Gluing.IsSeamHalf`: the cylinder, the rims of the edges and the squares.

## Main result

* `BorderedFloer.Gluing.IsSeamLift.exists_isSeamHalf`.
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped unitInterval

namespace BorderedFloer.Gluing

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : Type*} [TopologicalSpace X] {J K : Type*}

/-- A disc in a space which identifies, for every seam, two edges in its rim and nothing else. -/
structure IsSeamDisc (κ : E2 → X) (e : J × Bool → ℝ → E2) : Prop where
  /-- The disc is continuous. -/
  continuousOn_map : ContinuousOn κ (closedBall 0 1)
  /-- The edges are continuous. -/
  continuousOn_edge : ∀ p, ContinuousOn (e p) (Icc 0 1)
  /-- They lie in the rim. -/
  mapsTo_edge : ∀ p, MapsTo (e p) (Icc 0 1) (sphere 0 1)
  /-- They are embedded and disjoint. -/
  edge_injective : ∀ {p q u v}, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → e p u = e q v →
    p = q ∧ u = v
  /-- The edges of a seam are identified. -/
  apply_edge : ∀ s, ∀ u ∈ Icc (0 : ℝ) 1, κ (e (s, true) u) = κ (e (s, false) u)
  /-- Nothing else is identified. -/
  eq_or_of_apply_eq : ∀ {x y}, x ∈ closedBall (0 : E2) 1 → y ∈ closedBall (0 : E2) 1 →
    κ x = κ y → x = y ∨ ∃ s b, ∃ u ∈ Icc (0 : ℝ) 1, x = e (s, b) u ∧ y = e (s, !b) u

/-- An embedding `l` of a seamed disc in the sphere of a cut ball over the disc, which meets the
curves exactly along the seams, each in the curve of the same number. -/
structure IsSeamLift (F : Set X) (c : K ⊕ J → Set X) (G : E3 → X) (κ : E2 → X)
    (e : J × Bool → ℝ → E2) (l : E2 → E3) : Prop where
  /-- The lift is continuous. -/
  continuousOn_lift : ContinuousOn l (closedBall 0 1)
  /-- It is injective. -/
  injOn_lift : InjOn l (closedBall 0 1)
  /-- It lies in the sphere. -/
  mapsTo_lift : MapsTo l (closedBall 0 1) (sphere 0 1)
  /-- It lies over the disc. -/
  apply_lift : ∀ x ∈ closedBall (0 : E2) 1, G (l x) = κ x
  /-- The disc is in the surface. -/
  mapsTo_disc : MapsTo κ (closedBall 0 1) F
  /-- The seams lie on their curves. -/
  edge_mem : ∀ p, ∀ u ∈ Icc (0 : ℝ) 1, κ (e p u) ∈ c (.inr p.1)
  /-- The disc meets the curves only in the seams. -/
  exists_edge : ∀ x ∈ closedBall (0 : E2) 1, ∀ i, κ x ∈ c i →
    ∃ p : J × Bool, i = .inr p.1 ∧ ∃ u ∈ Icc (0 : ℝ) 1, x = e p u

/-- A cut ball as a cylinder `Φ` over its seamed disc: the edge `(s, b)` is on the rim of the disc
`β (s, b)` of the curve of `s`, which `ω s` turns into a square on that edge. -/
structure IsSeamHalf (G : E3 → X) (d : (K ⊕ J) × Bool → E2 → E3) (κ : E2 → X)
    (e : J × Bool → ℝ → E2) (Φ : Canon.planeDisc × I ≃ₜ closedBall (0 : E3) 1)
    (β : J × Bool → Bool) (ω : J → unitSquare ≃ₜ closedBall (0 : E2) 1) : Prop where
  /-- The frontier of the cylinder is the sphere. -/
  norm_eq_one_iff : ∀ p, ‖(Φ p : E3)‖ = 1 ↔ ‖(p.1 : E2)‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1
  /-- The bottom lies over the disc. -/
  apply_bottom : ∀ x : Canon.planeDisc, G (Φ (x, 0)) = κ x
  /-- Only the bottom lies over the disc. -/
  mem_image_iff : ∀ p, G (Φ p) ∈ κ '' closedBall 0 1 ↔ p.2 = 0
  /-- The two edges of a seam are on opposite discs. -/
  apply_not : ∀ s b, β (s, !b) = !β (s, b)
  /-- The bottom of a square is the edge. -/
  square_bottom : ∀ s b, ∀ r : unitSquare, (r : ℝ × ℝ).2 = 0 → ∀ x : Canon.planeDisc,
    (x : E2) = e (s, b) (r : ℝ × ℝ).1 → (Φ (x, 0) : E3) = d (.inr s, β (s, b)) (ω s r)
  /-- The rim of a disc is the boundary of the square. -/
  square_rim : ∀ s, ∀ r : unitSquare, ((r : ℝ × ℝ).1 = 0 ∨ (r : ℝ × ℝ).1 = 1 ∨
    (r : ℝ × ℝ).2 = 0 ∨ (r : ℝ × ℝ).2 = 1) ↔ ‖(ω s r : E2)‖ = 1
  /-- The discs of the other curves miss the disc. -/
  inl_notMem : ∀ a b, ∀ z ∈ closedBall (0 : E2) 1, G (d (.inl a, b) z) ∉ κ '' closedBall 0 1
  /-- A square meets the disc only in its bottom. -/
  square_mem_iff : ∀ s b, ∀ r : unitSquare,
    G (d (.inr s, b) (ω s r)) ∈ κ '' closedBall 0 1 ↔ (r : ℝ × ℝ).2 = 0

variable [T2Space X] {U F : Set X} {c : K ⊕ J → Set X} {G : E3 → X}
  {d : (K ⊕ J) × Bool → E2 → E3} {κ : E2 → X} {e : J × Bool → ℝ → E2} {l : E2 → E3}

omit [T2Space X] in
/-- **A cut ball over a seamed disc is a cylinder with squares on the seams.** -/
theorem IsSeamLift.exists_isSeamHalf (hl : IsSeamLift F c G κ e l) (hκ : IsSeamDisc κ e)
    (h : IsBallCut U F c G d) :
    ∃ Φ β ω, IsSeamHalf G d κ e Φ β ω := by
  classical
  have hI : IsPreconnected (Icc (0 : ℝ) 1) := isPreconnected_Icc
  have hin : ∀ p, ∀ u ∈ Icc (0 : ℝ) 1, e p u ∈ closedBall (0 : E2) 1 := fun p u hu =>
    sphere_subset_closedBall (hκ.mapsTo_edge p hu)
  have hle : ∀ p, ContinuousOn (fun u => l (e p u)) (Icc 0 1) := fun p =>
    hl.continuousOn_lift.comp (hκ.continuousOn_edge p) (hin p)
  -- each edge is on one rim
  have hrim : ∀ p, ∀ u ∈ Icc (0 : ℝ) 1, ∃ b, l (e p u) ∈ d (.inr p.1, b) '' sphere 0 1 :=
    fun p u hu => by
      obtain ⟨b, θ, hθ, he⟩ := h.exists_eq_disc_of_mem_curve
        (sphere_subset_closedBall (hl.mapsTo_lift (hin p u hu))) (i := .inr p.1)
        ((hl.apply_lift _ (hin p u hu)).symm ▸ hl.edge_mem p u hu)
      exact ⟨b, θ, hθ, he.symm⟩
  have hrc : ∀ q, IsClosed (d q '' sphere 0 1) := fun q =>
    ((isCompact_sphere (0 : E2) 1).image_of_continuousOn
      ((h.continuousOn_disc q).mono sphere_subset_closedBall)).isClosed
  have hrd : ∀ {q q' : (K ⊕ J) × Bool} {y : E3}, y ∈ d q '' sphere 0 1 → y ∈ d q' '' sphere 0 1 →
      q = q' := by
    rintro q q' y ⟨z, hz, rfl⟩ ⟨z', hz', e'⟩
    exact ((h.disc_injective (sphere_subset_closedBall hz') (sphere_subset_closedBall hz)
      e').1).symm
  choose β hβ₀ using fun p => hrim p 0 (left_mem_Icc.2 zero_le_one)
  have hβ : ∀ p, ∀ u ∈ Icc (0 : ℝ) 1, l (e p u) ∈ d (.inr p.1, β p) '' sphere 0 1 := by
    intro p u hu
    by_contra hne
    have hsplit : ∀ v ∈ Icc (0 : ℝ) 1, l (e p v) ∈
        d (.inr p.1, β p) '' sphere 0 1 ∪ d (.inr p.1, !β p) '' sphere 0 1 := fun v hv => by
      obtain ⟨b, hb⟩ := hrim p v hv
      rcases eq_or_ne b (β p) with rfl | hb'
      · exact .inl hb
      · exact .inr (Bool.eq_not.2 hb' ▸ hb)
    obtain ⟨y, -, hy1, hy2⟩ := isPreconnected_closed_iff.1 (hI.image _ (hle p)) _ _ (hrc _) (hrc _)
      (by rintro _ ⟨v, hv, rfl⟩; exact hsplit v hv)
      ⟨_, ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩, hβ₀ p⟩
      ⟨_, ⟨u, hu, rfl⟩, (hsplit u hu).resolve_left hne⟩
    exact Bool.not_ne_self (β p) (congrArg Prod.snd (hrd hy2 hy1))
  choose! θ hθs hθ using fun p u hu => hβ p u hu
  -- the two edges of a seam
  have hpair : ∀ s, ∀ u ∈ Icc (0 : ℝ) 1,
      β (s, false) = !β (s, true) ∧ θ (s, false) u = θ (s, true) u := by
    intro s u hu
    have h1 := sphere_subset_closedBall (hθs (s, true) u hu)
    have h2 := sphere_subset_closedBall (hθs (s, false) u hu)
    have hG : G (d (.inr s, β (s, true)) (θ (s, true) u)) =
        G (d (.inr s, β (s, false)) (θ (s, false) u)) := by
      rw [hθ (s, true) u hu, hθ (s, false) u hu, hl.apply_lift _ (hin _ u hu),
        hl.apply_lift _ (hin _ u hu), hκ.apply_edge s u hu]
    rcases h.eq_or_of_apply_eq (h.disc_mem_closedBall _ h1) (h.disc_mem_closedBall _ h2) hG with
      e' | ⟨i, b, z, hz, e1, e2⟩
    · rw [hθ (s, true) u hu, hθ (s, false) u hu] at e'
      have := (hκ.edge_injective hu hu (hl.injOn_lift (hin _ u hu) (hin _ u hu) e')).1
      exact absurd (congrArg Prod.snd this) Bool.noConfusion
    · obtain ⟨hq, rfl⟩ := h.disc_injective h1 hz e1
      obtain ⟨hq', hz'⟩ := h.disc_injective h2 hz e2
      refine ⟨?_, hz'⟩
      rw [show b = β (s, true) from (congrArg Prod.snd hq).symm] at hq'
      exact congrArg Prod.snd hq'
  have hθc : ∀ p, ContinuousOn (θ p) (Icc 0 1) := fun p u hu =>
    Canon.tendsto_of_unique_fibre (isCompact_closedBall (0 : E2) 1)
      (eventually_nhdsWithin_of_forall fun v hv => sphere_subset_closedBall (hθs p v hv))
      (h.continuousOn_disc (.inr p.1, β p))
      ((((hle p) u hu).congr (fun v hv => hθ p v hv) (hθ p u hu)).tendsto)
      fun z hz e' => (h.disc_injective hz (sphere_subset_closedBall (hθs p u hu)) e').2
  have hθi : ∀ p, InjOn (θ p) (Icc 0 1) := fun p u hu v hv e' => by
    have : l (e p u) = l (e p v) := by rw [← hθ p u hu, ← hθ p v hv, e']
    exact (hκ.edge_injective hu hv (hl.injOn_lift (hin p u hu) (hin p v hv) this)).2
  choose ω hω hωr using fun s => exists_squareChart (hθc (s, true)) (hθi (s, true))
    fun u hu => hθs (s, true) u hu
  obtain ⟨Φ, hΦ0, hΦn⟩ := exists_cylinderChart hl.continuousOn_lift hl.injOn_lift hl.mapsTo_lift
  -- only the bottom is over the disc
  have hover : ∀ y ∈ closedBall (0 : E3) 1, G y ∈ κ '' closedBall 0 1 →
      ∃ x ∈ closedBall (0 : E2) 1, l x = y := by
    rintro y hy ⟨x, hx, hxy⟩
    have hyx : G (l x) = G y := (hl.apply_lift x hx).trans hxy
    have hlx : l x ∈ closedBall (0 : E3) 1 := sphere_subset_closedBall (hl.mapsTo_lift hx)
    rcases h.eq_or_of_apply_eq hlx hy hyx with e' | ⟨i, b, z, hz, e1, rfl⟩
    · exact ⟨x, hx, e'⟩
    have hzs : z ∈ sphere (0 : E2) 1 := h.mem_sphere_of_disc_mem (p := (i, b)) hz
      (e1 ▸ (hl.apply_lift x hx).symm ▸ hl.mapsTo_disc hx)
    obtain ⟨⟨s, t⟩, rfl, u, hu, rfl⟩ := hl.exists_edge x hx i (by
      rw [← hl.apply_lift x hx, e1]
      exact (h.apply_rim_mem (i, b) hzs).2)
    refine ⟨e (s, !t) u, hin _ u hu, ?_⟩
    obtain ⟨hb, hz'⟩ := h.disc_injective (sphere_subset_closedBall (hθs (s, t) u hu)) hz
      ((hθ (s, t) u hu).trans e1)
    have hb' : β (s, t) = b := congrArg Prod.snd hb
    have hp := hpair s u hu
    cases t
    · rw [Bool.not_false, ← hθ (s, true) u hu]
      rw [hp.1] at hb'
      rw [← hb', Bool.not_not, ← hz', hp.2]
    · rw [Bool.not_true, ← hθ (s, false) u hu, hp.1, hp.2, hb', hz']
  have hbottom : ∀ x : Canon.planeDisc, G (Φ (x, 0)) = κ x := fun x => by
    rw [hΦ0, hl.apply_lift _ x.2]
  refine ⟨Φ, β, ω, hΦn, hbottom, fun p => ⟨fun hp => ?_, fun hp => ?_⟩, fun s b => ?_,
    fun s b r hr x hx => ?_, hωr, ?_, fun s b r => ⟨fun hm => ?_, fun hr => ?_⟩⟩
  · obtain ⟨x, hx, hxy⟩ := hover _ (Φ p).2 hp
    rw [← Φ.injective (Subtype.ext ((hΦ0 ⟨x, hx⟩).trans hxy) :
      Φ (⟨x, hx⟩, 0) = Φ p)]
  · exact ⟨p.1, p.1.2, by rw [show p = (p.1, 0) from Prod.ext rfl hp, hbottom]⟩
  · have := (hpair s 0 (left_mem_Icc.2 zero_le_one)).1
    cases b
    · rw [Bool.not_false, this, Bool.not_not]
    · rw [Bool.not_true, this]
  · rw [hΦ0, hx, hω s r hr, ← hθ (s, b) _ r.2.1]
    cases b
    · rw [(hpair s _ r.2.1).2]
    · rfl
  · rintro a b z hz hm
    obtain ⟨x, hx, hxy⟩ := hm
    have hzs := h.mem_sphere_of_disc_mem (p := (.inl a, b)) hz (hxy ▸ hl.mapsTo_disc hx)
    obtain ⟨p, hp, -⟩ :=
      hl.exists_edge x hx (.inl a) (hxy.symm ▸ (h.apply_rim_mem (.inl a, b) hzs).2)
    exact Sum.inl_ne_inr hp
  · obtain ⟨x, hx, hxy⟩ := hover _ (h.disc_mem_closedBall _ (ω s r).2) hm
    have hzs := h.mem_sphere_of_disc_mem (p := (.inr s, b)) (ω s r).2
      (hxy ▸ (hl.apply_lift x hx).symm ▸ hl.mapsTo_disc hx)
    obtain ⟨⟨s', t⟩, hs', u, hu, rfl⟩ := hl.exists_edge x hx (.inr s) (by
      rw [← hl.apply_lift x hx, hxy]
      exact (h.apply_rim_mem (.inr s, b) hzs).2)
    obtain rfl := Sum.inr_injective hs'
    obtain ⟨-, hz⟩ := h.disc_injective (sphere_subset_closedBall (hθs (s, t) u hu)) (ω s r).2
      ((hθ (s, t) u hu).trans hxy)
    have hr' : ω s r = ω s ⟨(u, 0), hu, left_mem_Icc.2 zero_le_one⟩ := Subtype.ext (by
      rw [hω s ⟨(u, 0), hu, left_mem_Icc.2 zero_le_one⟩ rfl, ← hz]
      cases t
      · exact (hpair s u hu).2
      · rfl)
    rw [(ω s).injective hr']
  · refine ⟨e (s, true) (r : ℝ × ℝ).1, hin _ _ r.2.1, ?_⟩
    rw [hω s r hr, ← hl.apply_lift _ (hin _ _ r.2.1), ← hθ (s, true) _ r.2.1]
    rcases eq_or_ne b (β (s, true)) with rfl | hb
    · rfl
    · rw [Bool.eq_not.2 hb]
      exact (h.apply_disc_not _ _ (sphere_subset_closedBall (hθs _ _ r.2.1))).symm

end BorderedFloer.Gluing
