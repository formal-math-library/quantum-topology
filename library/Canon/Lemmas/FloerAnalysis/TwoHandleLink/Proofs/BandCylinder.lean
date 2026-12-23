/-
A body cut along curves is a cylinder over a band that one of them crosses.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.Proofs.CylinderSquares
import Canon.Lemmas.FloerLinks.Greene.Recognition.Proofs.SlitBand

/-!
# Cutting a body into a cylinder over a band

A body that curves of its surface cut into a ball is a cylinder over any band of the surface that
one of the curves crosses in a fibre and the others avoid: slit along the fibre the band is a disc
in the sphere of the ball, and the disc of the crossing curve becomes the two walls over its ends.

## Main definitions

* `FloerAnalysis.TwoHandleLink.IsBandCylinder`: a body as a cylinder over a band.

## Main results

* `FloerAnalysis.TwoHandleLink.exists_isBandCylinder`: the cylinder.
-/

open Set Metric Topology BorderedFloer.Gluing FloerLinks.Greene
open scoped Real unitInterval

noncomputable section

namespace FloerAnalysis.TwoHandleLink

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {Y K : Type*} [TopologicalSpace Y] {H F : Set Y} {a : ℝ → ℝ → Y}

/-- The body `H` is a cylinder over the band `a` of its surface `F`, slit across, with the two walls
over the slit and pairs of discs of the rest of the frontier glued. -/
structure IsBandCylinder (H F : Set Y) (a : ℝ → ℝ → Y) (c : K → Set Y) (Γ : BandRect × I → Y)
    (q : K × Bool → closedBall (0 : E2) 1 → BandRect × I) : Prop where
  /-- The map is continuous. -/
  continuous_map : Continuous Γ
  /-- It is onto the body. -/
  range_eq : range Γ = H
  /-- The bottom is the band. -/
  apply_bottom : ∀ r : BandRect, Γ (r, 0) = a r.1.1 r.1.2
  /-- The walls over the ends are glued straight across. -/
  apply_wall : ∀ (r r' : BandRect) (h : I), r.1.1 = 0 → r'.1.1 = 2 * π → r.1.2 = r'.1.2 →
    Γ (r, h) = Γ (r', h)
  /-- The discs are continuous. -/
  continuous_disc : ∀ p, Continuous (q p)
  /-- They are embedded and disjoint. -/
  disc_injective : ∀ {p p' z z'}, q p z = q p' z' → p = p' ∧ z = z'
  /-- They lie off the bottom and the walls. -/
  disc_off : ∀ p z, (q p z).2 ≠ 0 ∧ (q p z).1.1.1 ≠ 0 ∧ (q p z).1.1.1 ≠ 2 * π
  /-- They lie in the frontier. -/
  disc_mem : ∀ p z, |(q p z).1.1.2| = 1 ∨ (q p z).2 = 1
  /-- The discs of a pair are glued. -/
  apply_disc : ∀ k z, Γ (q (k, true) z) = Γ (q (k, false) z)
  /-- Nothing else is glued. -/
  eq_or_of_apply_eq : ∀ {p p'}, Γ p = Γ p' → p = p' ∨
    (∃ k b z, p = q (k, b) z ∧ p' = q (k, !b) z) ∨ (p.2 = p'.2 ∧ p.1.1.2 = p'.1.1.2 ∧
      ((p.1.1.1 = 0 ∧ p'.1.1.1 = 2 * π) ∨ (p.1.1.1 = 2 * π ∧ p'.1.1.1 = 0)))
  /-- The surface comes from the frontier off the walls and the open discs. -/
  mem_iff : ∀ {p}, Γ p ∈ F ↔ (|p.1.1.2| = 1 ∨ p.2 = 0 ∨ p.2 = 1) ∧
    ∀ k (z : closedBall (0 : E2) 1), ‖(z : E2)‖ < 1 → p ≠ q k z
  /-- The rims of the discs lie over the curves. -/
  rim_eq : ∀ p, Γ '' (q p '' {z | ‖(z : E2)‖ = 1}) = c p.1

/-- The point of an end of the slit band at a parameter. -/
def endPoint (b : Bool) (u : ℝ) : BandRect :=
  ⟨(if b then 2 * π else 0, 2 * (projIcc 0 1 zero_le_one u : ℝ) - 1), by
      have := Real.pi_pos
      cases b <;> simp <;> positivity, by
    constructor <;> linarith [(projIcc (0 : ℝ) 1 zero_le_one u).2.1,
      (projIcc (0 : ℝ) 1 zero_le_one u).2.2]⟩

/-- The coordinates of a point of an end of the band. -/
theorem endPoint_coe (b : Bool) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (endPoint b u : ℝ × ℝ) = (if b then 2 * π else 0, 2 * u - 1) := by
  show (ite (b = true) (2 * π) 0, 2 * (projIcc 0 1 zero_le_one u : ℝ) - 1) = _
  rw [projIcc_of_mem _ hu]

/-- Every point on an end of the band is one of the end points. -/
theorem eq_endPoint (r : BandRect) (b : Bool) (h : r.1.1 = if b then 2 * π else 0) :
    r = endPoint b ((r.1.2 + 1) / 2) := by
  refine Subtype.ext ?_
  rw [endPoint_coe b ⟨by linarith [r.2.2.1], by linarith [r.2.2.2]⟩]
  exact Prod.ext h (by ring)

variable {c : K ⊕ Unit → Set Y} {χ : closedBall (0 : E2) 1 ≃ₜ BandRect} {κ : E2 → Y}
  {edge : Unit × Bool → ℝ → E2} {Γ : Canon.planeDisc × I → Y}
  {P : (K ⊕ Unit) × Bool → closedBall (0 : E2) 1 → Canon.planeDisc × I}
  {β : Unit × Bool → Bool} {ω : Unit → unitSquare ≃ₜ closedBall (0 : E2) 1}

/-- The cylinder over the disc is one over the slit band, the squares of the crossing curve being
the walls over its ends. -/
theorem exists_walls (hχ : ∀ z : closedBall (0 : E2) 1, ‖(z : E2)‖ = 1 ↔
      (χ z).1.1 = 0 ∨ (χ z).1.1 = 2 * π ∨ |(χ z).1.2| = 1)
    (hedge : ∀ (b : Bool) (u : ℝ) (r : BandRect), u ∈ Icc (0 : ℝ) 1 →
      (r : ℝ × ℝ) = (if b then 2 * π else 0, 2 * u - 1) → edge ((), b) u = χ.symm r)
    (hΓ : IsCylinderCut H F c κ edge Γ P β ω) :
    ∃ E : BandRect × I ≃ₜ Canon.planeDisc × I, (∀ r, E (r, 0) = (χ.symm r, 0)) ∧
      (∀ p, E p ∈ cylinderBoundary ↔
        (p.1.1.1 = 0 ∨ p.1.1.1 = 2 * π ∨ |p.1.1.2| = 1) ∨ p.2 = 0 ∨ p.2 = 1) ∧
      ∀ b (s : ↥unitSquare) (h : I), (h : ℝ) = (s : ℝ × ℝ).2 →
        E (endPoint b (s : ℝ × ℝ).1, h) = P (.inr (), β ((), b)) (ω () s) := by
  let α : Bool → ℝ → closedBall (0 : E2) 1 := fun b u => χ.symm (endPoint b u)
  have hαχ : ∀ b u, χ (α b u) = endPoint b u := fun b u => χ.apply_symm_apply _
  have hαinj : ∀ b b', ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      α b u = α b' v → b = b' ∧ u = v := fun b b' u hu v hv h => by
    have h' := congrArg (fun r : BandRect => (r : ℝ × ℝ)) (χ.symm.injective h)
    simp only [endPoint_coe b hu, endPoint_coe b' hv, Prod.mk.injEq] at h'
    refine ⟨?_, by linarith [h'.2]⟩
    cases b <;> cases b' <;> first | rfl | simp [Real.pi_ne_zero] at h'
  let S : Bool → unitSquare → Canon.planeDisc × I := fun b r => P (.inr (), β ((), b)) (ω () r)
  obtain ⟨Ψ, hΨ0, hΨb, hΨS⟩ := exists_cylinder_squares (α := α) (S := S)
    (fun b => (χ.symm.continuous.comp (Continuous.subtype_mk (continuous_const.prodMk
      ((continuous_const.mul (continuous_subtype_val.comp continuous_projIcc)).sub
        continuous_const)) _)).continuousOn)
    (fun b u hu => (hχ _).2 (by
      rw [hαχ, endPoint_coe b hu]
      cases b <;> simp))
    hαinj (fun b => (hΓ.continuous_disc _).comp (ω ()).continuous)
    (fun b b' r r' h => by
      obtain ⟨h1, h2⟩ := hΓ.disc_injective h
      refine ⟨by_contra fun hb => ?_, (ω ()).injective h2⟩
      have h3 : β ((), b) = β ((), b') := congrArg Prod.snd h1
      rw [Bool.eq_not_of_ne hb, hΓ.apply_not] at h3
      exact Bool.not_ne_self _ h3)
    (fun b r => hΓ.disc_mem _ _)
    (fun b r => Subtype.ext_iff.symm.trans (hΓ.square_mem_iff () _ r))
    fun b r hr => hΓ.square_bottom () b r hr _ (hedge b _ _ r.2.1 (endPoint_coe b r.2.1)).symm
  exact ⟨(χ.symm.prodCongr (Homeomorph.refl I)).trans Ψ, fun r => hΨ0 _, fun p => by
    show Ψ (χ.symm p.1, p.2) ∈ _ ↔ _
    rw [hΨb]
    show ‖(χ.symm p.1 : E2)‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1 ↔ _
    rw [hχ, χ.apply_symm_apply], hΨS⟩

/-- **A cut ball is a cylinder over a band that crosses one of its curves once.** -/
theorem exists_isBandCylinder [T2Space Y] [Finite K] {G : E3 → Y}
    {δ : (K ⊕ Unit) × Bool → E2 → E3} (h : IsBallCut H F c G δ)
    (ha : Continuous fun p : ℝ × ℝ => a p.1 p.2) (hper : ∀ t x, a (t + 2 * π) x = a t x)
    (hinj : ∀ {s t x y}, a s x = a t y → x = y ∧ ∃ m : ℤ, s - t = m * (2 * π))
    (hF : ∀ t x, a t x ∈ F)
    (hopen : ∀ t x : ℝ, |x| < 1 →
      (fun p : ℝ × ℝ => a p.1 p.2) '' (univ ×ˢ Icc (-1) 1) ∈ 𝓝[F] a t x)
    (hmiss : ∀ k t x, |x| ≤ 1 → a t x ∉ c (.inl k))
    (hcross : ∀ t x : ℝ, |x| ≤ 1 → (a t x ∈ c (.inr ()) ↔ ∃ m : ℤ, t = m * (2 * π))) :
    ∃ Γ q, IsBandCylinder H F a (fun k => c (.inl k)) Γ q := by
  obtain ⟨χ, κ, edge, Γ, P, β, ω, hκ, hχ, hedge, hΓ⟩ :=
    exists_isCylinderCut_of_band h ha hper hinj hF hopen hmiss hcross
  obtain ⟨E, hE0, hEb, hES⟩ := exists_walls hχ hedge hΓ
  have hβ : ∀ b, ∃ b', β ((), b') = b := fun b => by
    by_cases h : β ((), true) = b
    · exact ⟨true, h⟩
    · exact ⟨false, (hΓ.apply_not () true).trans (Bool.eq_not_of_ne (Ne.symm h)).symm⟩
  let q : K × Bool → closedBall (0 : E2) 1 → BandRect × I := fun p z =>
    E.symm (P (.inl p.1, p.2) z)
  have hEq : ∀ p z, E (q p z) = P (.inl p.1, p.2) z := fun p z => E.apply_symm_apply _
  -- the walls over the ends are the squares
  have hwall : ∀ (r : BandRect) (h : I) (b : Bool), r.1.1 = (if b then 2 * π else 0) →
      ∃ s : unitSquare, (s : ℝ × ℝ).1 = (r.1.2 + 1) / 2 ∧ (s : ℝ × ℝ).2 = h ∧
        E (r, h) = P (.inr (), β ((), b)) (ω () s) := fun r h b hb => by
    refine ⟨⟨((r.1.2 + 1) / 2, h), ⟨by linarith [r.2.2.1], by linarith [r.2.2.2]⟩, h.2⟩,
      rfl, rfl, ?_⟩
    rw [← hES b _ h rfl, ← eq_endPoint r b hb]
  have hsq : ∀ b z, ∃ b' r h, E (r, h) = P (.inr (), b) z ∧
      r = endPoint b' ((ω ()).symm z : ℝ × ℝ).1 ∧ (h : ℝ) = ((ω ()).symm z : ℝ × ℝ).2 ∧
      E (endPoint (!b') ((ω ()).symm z : ℝ × ℝ).1, h) = P (.inr (), !b) z := fun b z => by
    obtain ⟨b', hb'⟩ := hβ b
    set s := (ω ()).symm z
    have hs : ω () s = z := (ω ()).apply_symm_apply z
    refine ⟨b', _, ⟨(s : ℝ × ℝ).2, s.2.2⟩, ?_, rfl, rfl, ?_⟩
    · rw [hES b' s ⟨_, s.2.2⟩ rfl, hb', hs]
    · rw [hES (!b') s ⟨_, s.2.2⟩ rfl, hΓ.apply_not, hb', hs]
  have hoff : ∀ p z (b : Bool), (q p z).1.1.1 ≠ if b then 2 * π else 0 := fun p z b he => by
    obtain ⟨s, -, -, hs⟩ := hwall (q p z).1 (q p z).2 b he
    exact Sum.inl_ne_inr (congrArg Prod.fst (hΓ.disc_injective ((hEq p z).symm.trans hs)).1)
  have hpos : ∀ p z, (q p z).2 ≠ 0 := fun p z h0 => hΓ.inl_pos p.1 p.2 z (by
    rw [← hEq, show q p z = ((q p z).1, 0) from Prod.ext rfl h0, hE0])
  refine ⟨fun p => Γ (E p), q,
    { continuous_map := hΓ.continuous_map.comp E.continuous
      range_eq := (E.surjective.range_comp Γ).trans hΓ.range_eq
      apply_bottom := fun r => by rw [hE0, hΓ.apply_bottom, hκ, χ.apply_symm_apply]
      apply_wall := fun r r' h hr hr' hx => ?_
      continuous_disc := fun p => E.symm.continuous.comp (hΓ.continuous_disc _)
      disc_injective := fun {p p' z z'} e => ?_
      disc_off := fun p z => ⟨hpos p z, hoff p z false, hoff p z true⟩
      disc_mem := fun p z => ?_
      apply_disc := fun k z => ?_
      eq_or_of_apply_eq := fun {p p'} e => ?_
      mem_iff := fun {p} => ?_
      rim_eq := fun p => ?_ }⟩
  · obtain ⟨s, hs1, hs2, hs⟩ := hwall r h false hr
    obtain ⟨s', hs1', hs2', hs'⟩ := hwall r' h true hr'
    obtain rfl : s = s' :=
      Subtype.ext (Prod.ext (hs1.trans ((congrArg (fun x => (x + 1) / 2) hx).trans hs1'.symm))
        (hs2.trans hs2'.symm))
    rw [hs, hs', show β ((), true) = !β ((), false) from hΓ.apply_not () false]
    exact (hΓ.apply_disc _ _ _).symm
  · obtain ⟨h1, h2⟩ := hΓ.disc_injective (E.symm.injective e)
    exact ⟨Prod.ext (Sum.inl_injective (congrArg Prod.fst h1)) (congrArg (·.2) h1), h2⟩
  · rcases (hEb (q p z)).1 (by rw [hEq]; exact hΓ.disc_mem _ _) with (h | h | h) | h | h
    exacts [absurd h (hoff p z false), absurd h (hoff p z true), .inl h, absurd h (hpos p z),
      .inr h]
  · rw [hEq, hEq]
    exact hΓ.apply_disc _ false _
  · rcases hΓ.eq_or_of_apply_eq e with e | ⟨k | ⟨⟩, b, z, e, e'⟩
    · exact .inl (E.injective e)
    · exact .inr (.inl ⟨k, b, z, E.injective (e.trans (hEq (k, b) z).symm),
        E.injective (e'.trans (hEq (k, !b) z).symm)⟩)
    · obtain ⟨b', r, k, hr, rfl, -, hr'⟩ := hsq b z
      obtain rfl : p = _ := E.injective (e.trans hr.symm)
      obtain rfl : p' = _ := E.injective (e'.trans hr'.symm)
      refine .inr (.inr ⟨rfl, rfl, ?_⟩)
      cases b' <;> simp [endPoint]
  · rw [hΓ.mem_iff, hEb]
    constructor
    · rintro ⟨hb, hd⟩
      refine ⟨?_, fun k z hz e => hd _ z hz (by rw [e, hEq])⟩
      by_contra hn
      simp only [not_or] at hn
      have hend : ∃ b : Bool, p.1.1.1 = if b then 2 * π else 0 := by
        rcases hb with (h | h | h) | h | h
        exacts [⟨false, h⟩, ⟨true, h⟩, absurd h hn.1, absurd h hn.2.1, absurd h hn.2.2]
      obtain ⟨b, hb⟩ := hend
      obtain ⟨s, hs1, hs2, hs⟩ := hwall p.1 p.2 b hb
      refine hd (.inr (), β ((), b)) (ω () s)
        ((mem_closedBall_zero_iff.1 (ω () s).2).lt_of_ne fun h1 => ?_) hs
      rcases (hΓ.square_rim () s).2 h1 with h | h | h | h
      · exact hn.1 (by rw [abs_eq zero_le_one]; right; linarith)
      · exact hn.1 (by rw [abs_eq zero_le_one]; left; linarith)
      · exact hn.2.1 (Subtype.ext (hs2.symm.trans h))
      · exact hn.2.2 (Subtype.ext (hs2.symm.trans h))
    · rintro ⟨hb, hd⟩
      refine ⟨hb.elim (fun h => .inl (.inr (.inr h))) .inr, ?_⟩
      rintro ⟨k | ⟨⟩, b⟩ z hz e
      · exact hd (k, b) z hz (E.injective (by rw [hEq, e]))
      · obtain ⟨b', r, k, hr, rfl, hk, -⟩ := hsq b z
        obtain rfl : p = _ := E.injective (e.trans hr.symm)
        set s := (ω ()).symm z
        have hn : ∀ {v : Prop}, (v → (s : ℝ × ℝ).1 = 0 ∨ (s : ℝ × ℝ).1 = 1 ∨
            (s : ℝ × ℝ).2 = 0 ∨ (s : ℝ × ℝ).2 = 1) → ¬ v := fun hv v' => by
          have := (hΓ.square_rim () s).1 (hv v')
          rw [show ω () s = z from (ω ()).apply_symm_apply z] at this
          linarith
        rcases hb with h | h | h
        · refine hn (fun h => ?_) h
          simp only [endPoint_coe b' s.2.1] at h
          rcases (abs_eq zero_le_one).1 h with h' | h'
          · exact .inr (.inl (by linarith))
          · exact .inl (by linarith)
        · exact hn (fun h => .inr (.inr (.inl (by rw [← hk, show k = 0 from h]; rfl)))) h
        · exact hn (fun h => .inr (.inr (.inr (by rw [← hk, show k = 1 from h]; rfl)))) h
  · rw [← hΓ.rim_eq (.inl p.1, p.2), image_image, image_image]
    exact image_congr fun z _ => congrArg Γ (hEq p z)

end FloerAnalysis.TwoHandleLink
