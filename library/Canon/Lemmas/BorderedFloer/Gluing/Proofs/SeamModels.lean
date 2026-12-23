/-
The models in which two cut balls are stacked along a common disc.
-/
import Canon.Lemmas.BordismPresentation.Model.Fill.Square
import Canon.Models.InvarianceOfDomain.Final
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.BallUnion

/-!
# Models for stacking balls

A ball with a disc in its sphere is a cylinder over that disc, two such cylinders stack to a ball,
and a disc with an arc in its rim is a square with the arc as bottom.

## Main results

* `BorderedFloer.Gluing.exists_cylinderChart`: the ball as a cylinder.
* `BorderedFloer.Gluing.exists_stackChart`: the double cylinder as a ball.
* `BorderedFloer.Gluing.exists_squareChart`: the disc as a square.
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped unitInterval

namespace BorderedFloer.Gluing

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit square, for a disc with an arc in its rim. -/
abbrev unitSquare : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

/-- A homeomorphism of the closed ball keeps its open ball. -/
theorem norm_lt_one_of_homeomorph (θ : closedBall (0 : E3) 1 ≃ₜ closedBall (0 : E3) 1)
    {p : closedBall (0 : E3) 1} (hp : ‖(p : E3)‖ < 1) : ‖(θ p : E3)‖ < 1 := by
  classical
  let f : E3 → E3 := fun v => if hv : v ∈ closedBall (0 : E3) 1 then θ ⟨v, hv⟩ else 0
  have hf : ∀ v (hv : v ∈ closedBall (0 : E3) 1), f v = θ ⟨v, hv⟩ := fun v hv => dif_pos hv
  have hsub : ball (0 : E3) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hc : ContinuousOn f (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp θ.continuous).congr fun v => (hf v v.2).symm
  have hi : InjOn f (ball 0 1) := fun v hv w hw e => by
    rw [hf v (hsub hv), hf w (hsub hw)] at e
    exact congrArg Subtype.val (θ.injective (Subtype.ext e))
  have hop : IsOpen (f '' ball (0 : E3) 1) :=
    InvarianceOfDomain.isOpen_image_of_charted (E := E3) (F := E3) rfl isOpen_ball (hc.mono hsub) hi
  have himage : f '' ball (0 : E3) 1 ⊆ closedBall 0 1 := by
    rintro _ ⟨v, hv, rfl⟩
    rw [hf v (hsub hv)]
    exact (θ _).2
  have := interior_maximal himage hop ⟨p, mem_ball_zero_iff.2 hp, hf p p.2⟩
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at this
  exact this

/-- A homeomorphism of the closed ball keeps its sphere. -/
theorem norm_eq_one_iff_of_homeomorph (θ : closedBall (0 : E3) 1 ≃ₜ closedBall (0 : E3) 1)
    (p : closedBall (0 : E3) 1) : ‖(θ p : E3)‖ = 1 ↔ ‖(p : E3)‖ = 1 := by
  have h1 : ‖(p : E3)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2
  have h2 : ‖(θ p : E3)‖ ≤ 1 := mem_closedBall_zero_iff.1 (θ p).2
  constructor <;> intro h
  · refine h1.antisymm (not_lt.1 fun hlt => ?_)
    exact (norm_lt_one_of_homeomorph θ hlt).ne h
  · refine h2.antisymm (not_lt.1 fun hlt => ?_)
    have := norm_lt_one_of_homeomorph θ.symm hlt
    rw [θ.symm_apply_apply] at this
    exact this.ne h

/-- **The ball is a cylinder over an embedded disc of its sphere.** -/
theorem exists_cylinderChart {l : E2 → E3} (hc : ContinuousOn l (closedBall 0 1))
    (hi : InjOn l (closedBall 0 1)) (hs : MapsTo l (closedBall 0 1) (sphere 0 1)) :
    ∃ Φ : Canon.planeDisc × I ≃ₜ closedBall (0 : E3) 1,
      (∀ x : Canon.planeDisc, (Φ (x, 0) : E3) = l x) ∧
      ∀ p, ‖(Φ p : E3)‖ = 1 ↔ ‖(p.1 : E2)‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1 := by
  have hm : ∀ x : Canon.planeDisc, l x ∈ closedBall (0 : E3) 1 := fun x =>
    sphere_subset_closedBall (hs x.2)
  let f : Canon.planeDisc → closedBall (0 : E3) 1 := fun x => ⟨l x, hm x⟩
  have hfc : Continuous f := hc.domRestrict.subtype_mk hm
  have hfe : IsEmbedding f := (hfc.isClosedEmbedding fun x y e =>
    Subtype.ext (hi x.2 y.2 (congrArg Subtype.val e :))).isEmbedding
  obtain ⟨H, hH, hHr, hH0, hHS⟩ := Canon.exists_cylinder_of_disc
    (φ := id) (f := f) IsEmbedding.id hfe (by
      rintro _ ⟨x, rfl⟩
      exact ⟨f x, mem_sphere_zero_iff_norm.1 (hs x.2), rfl⟩)
  have hHb : Bijective H := ⟨hH.injective, range_eq_univ.1 (hHr.trans range_id)⟩
  let Φ : Canon.planeDisc × I ≃ₜ closedBall (0 : E3) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective H hHb) hH.continuous
  obtain ⟨Θ, hΘ⟩ := Canon.exists_homeomorph_cylinder_closedBall
  refine ⟨Φ, fun x => congrArg Subtype.val (hH0 x), fun p => ?_⟩
  rw [← hΘ p]
  have := norm_eq_one_iff_of_homeomorph (Θ.symm.trans Φ) (Θ p)
  simpa using this

/-- **Two stacked cylinders are a ball.** -/
theorem exists_stackChart :
    ∃ Θ : Canon.planeDisc × Icc (-1 : ℝ) 1 ≃ₜ closedBall (0 : E3) 1,
      ∀ p, ‖(Θ p : E3)‖ = 1 ↔ ‖(p.1 : E2)‖ = 1 ∨ (p.2 : ℝ) = -1 ∨ (p.2 : ℝ) = 1 := by
  obtain ⟨Θ, hΘ⟩ := Canon.exists_homeomorph_cylinder_closedBall
  let a : Icc (-1 : ℝ) 1 ≃ₜ I :=
    { toFun := fun t => ⟨((t : ℝ) + 1) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
      invFun := fun s => ⟨2 * (s : ℝ) - 1, by linarith [s.2.1], by linarith [s.2.2]⟩
      left_inv := fun t => Subtype.ext (by ring : 2 * (((t : ℝ) + 1) / 2) - 1 = t)
      right_inv := fun s => Subtype.ext (by ring : (2 * (s : ℝ) - 1 + 1) / 2 = s)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨((Homeomorph.refl _).prodCongr a).trans Θ, fun p => ?_⟩
  rw [show ((((Homeomorph.refl _).prodCongr a).trans Θ) p) = Θ (p.1, a p.2) from rfl, hΘ]
  refine or_congr Iff.rfl (or_congr ?_ ?_) <;>
  · simp only [Subtype.ext_iff, a, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, Icc.coe_zero,
      Icc.coe_one]
    constructor <;> intro h <;> linarith

/-- **A disc with an arc in its rim is a square with that arc as bottom.** -/
theorem exists_squareChart {α : ℝ → E2} (hc : ContinuousOn α (Icc 0 1))
    (hi : InjOn α (Icc 0 1)) (hs : MapsTo α (Icc 0 1) (sphere 0 1)) :
    ∃ ω : unitSquare ≃ₜ closedBall (0 : E2) 1,
      (∀ p : unitSquare, (p : ℝ × ℝ).2 = 0 → (ω p : E2) = α (p : ℝ × ℝ).1) ∧
      ∀ p : unitSquare, ((p : ℝ × ℝ).1 = 0 ∨ (p : ℝ × ℝ).1 = 1 ∨ (p : ℝ × ℝ).2 = 0 ∨
        (p : ℝ × ℝ).2 = 1) ↔ ‖(ω p : E2)‖ = 1 := by
  let L := Complex.orthonormalBasisOneI.repr
  let κ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : E2) 1 :=
    L.toHomeomorph.subtype fun z => by simp
  have hκ : ∀ z, ‖(κ z : E2)‖ = ‖(z : ℂ)‖ := fun z => L.norm_map z
  obtain ⟨e, he⟩ := exists_homeomorph_rectangle_closedBall (zero_lt_one (α := ℝ))
    (zero_lt_one (α := ℝ))
  let a : C(I, unitSquare) := ⟨fun t => ⟨((t : ℝ), 0), t.2, by simp⟩, by fun_prop⟩
  obtain ⟨h₁, ha₁, hn₁⟩ := BordismPresentation.Model.Fill.exists_homeomorph_of_arc e a
    (fun s t hst => Subtype.ext (congrArg (fun q : unitSquare => (q : ℝ × ℝ).1) hst :))
    fun t => (he (a t)).1 (.inr (.inr (.inl rfl)))
  let b : C(I, closedBall (0 : E2) 1) :=
    ⟨fun t => ⟨α t, sphere_subset_closedBall (hs t.2)⟩, hc.domRestrict.subtype_mk _⟩
  obtain ⟨h₂, ha₂, hn₂⟩ := BordismPresentation.Model.Fill.exists_homeomorph_of_arc κ.symm b
    (fun s t hst => Subtype.ext (hi s.2 t.2 (congrArg Subtype.val hst :))) fun t => by
      rw [← hκ, κ.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.1 (hs t.2)
  refine ⟨h₁.trans h₂.symm, fun p hp => ?_, fun p => ?_⟩
  · have hpa : p = a ⟨(p : ℝ × ℝ).1, p.2.1⟩ := Subtype.ext (Prod.ext rfl hp)
    conv_lhs => rw [hpa]
    rw [Homeomorph.trans_apply, ha₁, ← ha₂, h₂.symm_apply_apply]
    rfl
  · rw [he, ← hn₁, Homeomorph.trans_apply]
    have := hn₂ (h₂.symm (h₁ p))
    rw [h₂.apply_symm_apply] at this
    rw [this, ← hκ (κ.symm (h₂.symm (h₁ p))), κ.apply_symm_apply]

end BorderedFloer.Gluing
