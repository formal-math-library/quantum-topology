/-
Cut cylinders: cut balls in the coordinates of their seamed disc.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.SeamHalf

/-!
# Cut cylinders

A cut ball over a seamed disc, read on the cylinder over that disc.  Its bottom is the disc, the
other discs stay off the bottom and the squares of the seams stand on their edges.

## Main definitions

* `BorderedFloer.Gluing.cylinderBoundary`: the frontier of a cylinder of heights `[0, 1]`.
* `BorderedFloer.Gluing.IsCylinderCut`: a cut ball on a cylinder over a seamed disc.

## Main result

* `BorderedFloer.Gluing.IsSeamLift.exists_isCylinderCut`.
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace BorderedFloer.Gluing

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : Type*} [TopologicalSpace X] {J K : Type*}

/-- The bottom, side and top of a cylinder of heights `[0, 1]`. -/
def cylinderBoundary : Set (Canon.planeDisc × I) :=
  {q | ‖(q.1 : E2)‖ = 1 ∨ q.2 = 0 ∨ q.2 = 1}

/-- The map `Γ` of the cylinder identifies just the discs `P (i, true)` and `P (i, false)`; its
bottom is the seamed disc `κ`, and the square `ω s` of the disc `β (s, b)` stands on the edge
`e (s, b)`. -/
structure IsCylinderCut (U F : Set X) (c : K ⊕ J → Set X) (κ : E2 → X) (e : J × Bool → ℝ → E2)
    (Γ : Canon.planeDisc × I → X)
    (P : (K ⊕ J) × Bool → closedBall (0 : E2) 1 → Canon.planeDisc × I) (β : J × Bool → Bool)
    (ω : J → unitSquare ≃ₜ closedBall (0 : E2) 1) : Prop where
  /-- The map is continuous. -/
  continuous_map : Continuous Γ
  /-- It is onto the body. -/
  range_eq : range Γ = U
  /-- The discs are continuous. -/
  continuous_disc : ∀ p, Continuous (P p)
  /-- They lie in the frontier. -/
  disc_mem : ∀ p z, P p z ∈ cylinderBoundary
  /-- They are embedded and disjoint. -/
  disc_injective : ∀ {p q z w}, P p z = P q w → p = q ∧ z = w
  /-- The discs of a pair are identified. -/
  apply_disc : ∀ i b z, Γ (P (i, !b) z) = Γ (P (i, b) z)
  /-- Nothing else is identified. -/
  eq_or_of_apply_eq : ∀ {x y}, Γ x = Γ y → x = y ∨ ∃ i b z, x = P (i, b) z ∧ y = P (i, !b) z
  /-- The surface comes from the frontier off the open discs. -/
  mem_iff : ∀ x, Γ x ∈ F ↔
    x ∈ cylinderBoundary ∧ ∀ p (z : closedBall (0 : E2) 1), ‖(z : E2)‖ < 1 → x ≠ P p z
  /-- The rims are over the curves. -/
  rim_eq : ∀ p, Γ '' (P p '' {z | ‖(z : E2)‖ = 1}) = c p.1
  /-- The bottom lies over the disc. -/
  apply_bottom : ∀ x : Canon.planeDisc, Γ (x, 0) = κ x
  /-- Only the bottom lies over the disc. -/
  mem_image_iff : ∀ x, Γ x ∈ κ '' closedBall 0 1 ↔ x.2 = 0
  /-- The two edges of a seam are on opposite discs. -/
  apply_not : ∀ s b, β (s, !b) = !β (s, b)
  /-- The rim of a disc is the boundary of the square. -/
  square_rim : ∀ s, ∀ r : unitSquare, ((r : ℝ × ℝ).1 = 0 ∨ (r : ℝ × ℝ).1 = 1 ∨
    (r : ℝ × ℝ).2 = 0 ∨ (r : ℝ × ℝ).2 = 1) ↔ ‖(ω s r : E2)‖ = 1
  /-- The bottom of a square is the edge. -/
  square_bottom : ∀ s b, ∀ r : unitSquare, (r : ℝ × ℝ).2 = 0 → ∀ x : Canon.planeDisc,
    (x : E2) = e (s, b) (r : ℝ × ℝ).1 → P (.inr s, β (s, b)) (ω s r) = (x, 0)
  /-- The discs of the other curves are off the bottom. -/
  inl_pos : ∀ a b z, (P (.inl a, b) z).2 ≠ 0
  /-- A square meets the bottom only in its bottom. -/
  square_mem_iff : ∀ s b, ∀ r : unitSquare, (P (.inr s, b) (ω s r)).2 = 0 ↔ (r : ℝ × ℝ).2 = 0

variable [T2Space X] {U F : Set X} {c : K ⊕ J → Set X} {G : E3 → X}
  {d : (K ⊕ J) × Bool → E2 → E3} {κ : E2 → X} {e : J × Bool → ℝ → E2} {l : E2 → E3}

omit [T2Space X] in
/-- **A cut ball over a seamed disc is a cut cylinder.** -/
theorem IsSeamLift.exists_isCylinderCut (hl : IsSeamLift F c G κ e l) (hκ : IsSeamDisc κ e)
    (h : IsBallCut U F c G d) :
    ∃ Γ P β ω, IsCylinderCut U F c κ e Γ P β ω := by
  obtain ⟨Φ, β, ω, hH⟩ := hl.exists_isSeamHalf hκ h
  have hm : ∀ p (z : closedBall (0 : E2) 1), d p z ∈ closedBall (0 : E3) 1 := fun p z =>
    h.disc_mem_closedBall p z.2
  set P : (K ⊕ J) × Bool → closedBall (0 : E2) 1 → Canon.planeDisc × I := fun p z =>
    Φ.symm ⟨d p z, hm p z⟩
  have hP : ∀ p z, (Φ (P p z) : E3) = d p z := fun p z =>
    congrArg Subtype.val (Φ.apply_symm_apply _)
  have hbd : ∀ x, x ∈ cylinderBoundary ↔ (Φ x : E3) ∈ sphere (0 : E3) 1 := fun x => by
    rw [mem_sphere_zero_iff_norm, hH.norm_eq_one_iff]
    exact Iff.rfl
  have hx : ∀ x, (Φ x : E3) ∈ closedBall (0 : E3) 1 := fun x => (Φ x).2
  refine ⟨fun x => G (Φ x), P, β, ω,
    { continuous_map := h.continuousOn_map.comp_continuous
        (continuous_subtype_val.comp Φ.continuous) hx
      range_eq := ?_
      continuous_disc := fun p => Φ.symm.continuous.comp
        ((h.continuousOn_disc p).domRestrict.subtype_mk _)
      disc_mem := fun p z => (hbd _).2 (by rw [hP]; exact h.mapsTo_disc p z.2)
      disc_injective := fun {p q z w} e' => ?_
      apply_disc := fun i b z => by simp only [hP]; exact h.apply_disc_not i b z.2
      eq_or_of_apply_eq := fun {x y} e' => ?_
      mem_iff := fun x => ?_
      rim_eq := fun p => ?_
      apply_bottom := hH.apply_bottom
      mem_image_iff := hH.mem_image_iff
      apply_not := hH.apply_not
      square_rim := hH.square_rim
      square_bottom := fun s b r hr x hx' => ?_
      inl_pos := fun a b z h0 => ?_
      square_mem_iff := fun s b r => ?_ }⟩
  · rw [← h.image_eq]
    ext v
    exact ⟨fun ⟨x, hxv⟩ => ⟨_, hx x, hxv⟩, fun ⟨y, hy, hyv⟩ => ⟨Φ.symm ⟨y, hy⟩, by simpa using hyv⟩⟩
  · have := congrArg (fun x => (Φ x : E3)) e'
    simp only [hP] at this
    obtain ⟨hpq, hzw⟩ := h.disc_injective z.2 w.2 this
    exact ⟨hpq, Subtype.ext hzw⟩
  · rcases h.eq_or_of_apply_eq (hx x) (hx y) e' with e'' | ⟨i, b, z, hz, e1, e2⟩
    · exact .inl (Φ.injective (Subtype.ext e''))
    · exact .inr ⟨i, b, ⟨z, hz⟩, Φ.injective (Subtype.ext (by rw [hP, e1])),
        Φ.injective (Subtype.ext (by rw [hP, e2]))⟩
  · rw [h.mem_iff (hx x), hbd]
    refine and_congr_right fun _ => ⟨fun hp p z hz e' => hp p
      ⟨z, mem_ball_zero_iff.2 hz, by rw [e', hP]⟩, fun hp p => ?_⟩
    rintro ⟨z, hz, hzx⟩
    exact hp p ⟨z, ball_subset_closedBall hz⟩ (mem_ball_zero_iff.1 hz)
      (Φ.injective (Subtype.ext (by rw [hP, hzx])))
  · rw [← h.rim_eq p]
    ext v
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩, by simp only [hP]⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩,
        by simp only [hP]⟩
  · refine Φ.injective (Subtype.ext ?_)
    rw [hP, ← hH.square_bottom s b r hr x hx']
  · refine hH.inl_notMem a b z z.2 ?_
    rw [← hP]
    exact (hH.mem_image_iff _).2 h0
  · rw [← hH.mem_image_iff, hP, hH.square_mem_iff]

end BorderedFloer.Gluing
