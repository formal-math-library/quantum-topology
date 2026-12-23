/-
Diagrams with the figure of the part of a diagram between two heights.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.Section
import Canon.Lemmas.RibbonGraph.Surface.Category
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Network

/-!
# Pieces of a diagram

A diagram over the square with the figure of the slab of another between two heights consists of
its points there, stretched.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.scaleHeight`, `DefectTQFT.FrobeniusNetwork.IsPiece`.

## Main results

* `DefectTQFT.FrobeniusNetwork.IsPiece.exists_point`,
  `DefectTQFT.FrobeniusNetwork.IsPiece.exists_of_point`: the ribbons.
* `DefectTQFT.FrobeniusNetwork.IsPiece.planarTrace_eq`: the trace.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

/-- The stretching of the heights from `a` to `b` onto those from `0` to `1`, in space. -/
def scaleHeight (a b : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, (p.2.2 - a) / (b - a))

/-- The stretching of the heights in the plane `(y, t)`. -/
def scaleTrace (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, (p.2 - a) / (b - a))

theorem scaleTrace_injective {a b : ℝ} (hab : a < b) : Function.Injective (scaleTrace a b) :=
  fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (sub_left_injective ((div_left_inj' (sub_pos.2 hab).ne').1 h2))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y A B : Boundary C}

/-- The diagram `T` has the figure of the part of `D` between the heights `a` and `b`. -/
def IsPiece (T : Diagram X Y) (D : Diagram A B) (a b : ℝ) : Prop :=
  T.figure.toSurface = D.figure.toSurface.slabPart a b

variable {T : Diagram X Y} {D : Diagram A B} {a b : ℝ}

/-- The ribbons of a piece as points of the stretched ribbons of the diagram. -/
theorem IsPiece.mem_figure_iff (h : IsPiece T D a b)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ T.figure.1 ↔ ∃ z₀ ∈ D.figure.1, z₀.1.2.2 ∈ Icc a b ∧
      z = (scaleHeight a b z₀.1, slabDeriv a b z₀.2.1, slabDeriv a b z₀.2.2.1, z₀.2.2.2) := by
  let e : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C →
      ((ℝ × ℝ) × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C :=
    fun z => (((z.1.1, z.1.2.1), z.1.2.2), z.2)
  have he : Function.Injective e := fun z w h => by
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.1.1.1 (Prod.ext h.1.1.2 h.1.2)) h.2
  have h1 : e '' T.figure.1 = (D.figure.toSurface.slabPart a b).1 := congrArg Prod.fst h
  rw [← he.mem_set_image (s := T.figure.1), h1]
  simp only [SurfaceFigure.slabPart, SurfaceFigure.mapSpace, SurfaceFigure.inside, mem_image,
    mem_ofPred_eq, spaceMapDeriv_slabMap]
  constructor
  · rintro ⟨_, ⟨⟨z₀, hz₀, rfl⟩, -, hab⟩, e'⟩
    exact ⟨z₀, hz₀, hab, he e'.symm⟩
  · rintro ⟨z₀, hz₀, hab, rfl⟩
    exact ⟨e z₀, ⟨⟨z₀, hz₀, rfl⟩, mem_univ _, hab⟩, rfl⟩

/-- A point of a ribbon of a piece, with its velocity and framing. -/
theorem IsPiece.exists_point (h : IsPiece T D a b) (r : Fin T.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ r', ∃ s' ∈ Icc (0 : ℝ) 1, (D.strand r' s').2.2 ∈ Icc a b ∧
      T.strand r s = scaleHeight a b (D.strand r' s') ∧
      T.colouring.ribbon r = D.colouring.ribbon r' ∧
      (∃ x > (0 : ℝ), outward (T.graph.dir r) • deriv (T.strand r) s =
        (x * outward (D.graph.dir r')) • slabDeriv a b (deriv (D.strand r') s')) ∧
      ∃ y > (0 : ℝ), ∃ w : ℝ, T.framing r s =
        slabDeriv a b (y • D.framing r' s' + w • deriv (D.strand r') s') := by
  have hz : (T.strand r s, ((1 : ℝ) * outward (T.graph.dir r)) • deriv (T.strand r) s,
      (1 : ℝ) • T.framing r s + (0 : ℝ) • deriv (T.strand r) s, T.colouring.ribbon r) ∈
      T.figure.1 := ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
  obtain ⟨_, ⟨r', s', hs', x, hx, y, hy, w, rfl⟩, hab, e⟩ := h.mem_figure_iff.1 hz
  simp only [Prod.mk.injEq, one_mul, one_smul, zero_smul, add_zero, map_smul] at e
  exact ⟨r', s', hs', hab, e.1, e.2.2.2, ⟨x, hx, e.2.1⟩, y, hy, w, e.2.2.1⟩

/-- A point of a ribbon between the heights is a point of the piece. -/
theorem IsPiece.exists_of_point (h : IsPiece T D a b) (r' : Fin D.graph.ribbons) {s' : ℝ}
    (hs' : s' ∈ Icc (0 : ℝ) 1) (hab : (D.strand r' s').2.2 ∈ Icc a b) :
    ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, T.strand r s = scaleHeight a b (D.strand r' s') ∧
      T.colouring.ribbon r = D.colouring.ribbon r' ∧
      ∃ x > (0 : ℝ), outward (T.graph.dir r) • deriv (T.strand r) s =
        (x * outward (D.graph.dir r')) • slabDeriv a b (deriv (D.strand r') s') := by
  obtain ⟨r, s, hs, x, hx, y, hy, w, e⟩ := h.mem_figure_iff.2
    ⟨(D.strand r' s', ((1 : ℝ) * outward (D.graph.dir r')) • deriv (D.strand r') s',
      (1 : ℝ) • D.framing r' s' + (0 : ℝ) • deriv (D.strand r') s', D.colouring.ribbon r'),
      ⟨r', s', hs', 1, one_pos, 1, one_pos, 0, rfl⟩, hab, rfl⟩
  simp only [Prod.mk.injEq, one_mul, map_smul] at e
  refine ⟨r, s, hs, e.1.symm, e.2.2.2.symm, x⁻¹, inv_pos.2 hx, ?_⟩
  rw [mul_smul x⁻¹, e.2.1, smul_smul x⁻¹, ← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]

/-- The coupons of a piece are the stretched coupons of the diagram that meet the heights. -/
theorem IsPiece.exists_coupon (h : IsPiece T D a b) (c : Fin T.graph.coupons) :
    ∃ c', (∃ q ∈ unitSquare, (D.plaque c' q).2.2 ∈ Icc a b) ∧
      (∀ q ∈ unitSquare, T.plaque c q = scaleHeight a b (D.plaque c' q)) ∧
      Arrow.mk (T.colouring.coupon c) = Arrow.mk (D.colouring.coupon c') := by
  have hmem : ((fun q : unitSquare => (((T.plaque c q).1, (T.plaque c q).2.1),
      (T.plaque c q).2.2)), Arrow.mk (T.colouring.coupon c)) ∈
      (D.figure.toSurface.slabPart a b).2 := by
    rw [← h]
    exact ⟨(_, _), ⟨c, rfl⟩, rfl⟩
  obtain ⟨_, ⟨⟨_, ⟨c', rfl⟩, rfl⟩, _, ⟨q, rfl⟩, -, hab⟩, e⟩ := hmem
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  refine ⟨c', ⟨q, q.2, hab⟩, fun q hq => ?_, e2.symm⟩
  have e3 := congrFun e1 ⟨q, hq⟩
  simp only [slabMap, Function.comp_apply, Prod.mk.injEq] at e3
  exact Prod.ext e3.1.1.symm (Prod.ext e3.1.2.symm e3.2.symm)

/-- A coupon that meets the heights is a coupon of the piece. -/
theorem IsPiece.exists_of_coupon (h : IsPiece T D a b) (c' : Fin D.graph.coupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) (hab : (D.plaque c' q).2.2 ∈ Icc a b) :
    ∃ c, (∀ q ∈ unitSquare, T.plaque c q = scaleHeight a b (D.plaque c' q)) ∧
      Arrow.mk (T.colouring.coupon c) = Arrow.mk (D.colouring.coupon c') := by
  have hmem : (slabMap a b ∘ fun q : unitSquare => (((D.plaque c' q).1, (D.plaque c' q).2.1),
      (D.plaque c' q).2.2), Arrow.mk (D.colouring.coupon c')) ∈ T.figure.toSurface.2 := by
    rw [h]
    exact ⟨(_, _), ⟨⟨(_, _), ⟨c', rfl⟩, rfl⟩, _, ⟨⟨q, hq⟩, rfl⟩, mem_univ _, hab⟩, rfl⟩
  obtain ⟨_, ⟨c, rfl⟩, e⟩ := hmem
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  refine ⟨c, fun q hq => ?_, e2⟩
  have e3 := congrFun e1 ⟨q, hq⟩
  simp only [slabMap, Function.comp_apply, Prod.mk.injEq] at e3
  exact Prod.ext e3.1.1 (Prod.ext e3.1.2 e3.2)

/-- The points of a coupon of a diagram avoid the heights or lie between them. -/
def CouponsSeparated (D : Diagram A B) (a b : ℝ) : Prop :=
  ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∈ Icc a b →
    ∀ q' ∈ unitSquare, (D.plaque c q').2.2 ∈ Icc a b

/-- **The trace of a piece.** -/
theorem IsPiece.planarTrace_eq (h : IsPiece T D a b) (hsep : CouponsSeparated D a b) :
    planarTrace T = scaleTrace a b '' (planarTrace D ∩ {p | p.2 ∈ Icc a b}) := by
  ext x
  simp only [planarTrace, mem_union, mem_iUnion, mem_image, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro (⟨r, s, hs, rfl⟩ | ⟨c, q, hq, rfl⟩)
    · obtain ⟨r', s', hs', hab, e, -⟩ := h.exists_point r hs
      exact ⟨_, ⟨Or.inl ⟨r', s', hs', rfl⟩, hab⟩, by rw [e]; rfl⟩
    · obtain ⟨c', ⟨q', hq', hab⟩, e, -⟩ := h.exists_coupon c
      exact ⟨_, ⟨Or.inr ⟨c', q, hq, rfl⟩, hsep c' q' hq' hab q hq⟩, by rw [e q hq]; rfl⟩
  · rintro ⟨_, ⟨⟨r', s', hs', rfl⟩ | ⟨c', q, hq, rfl⟩, hab⟩, rfl⟩
    · obtain ⟨r, s, hs, e, -⟩ := h.exists_of_point r' hs' hab
      exact Or.inl ⟨r, s, hs, by rw [e]; rfl⟩
    · obtain ⟨c, e, -⟩ := h.exists_of_coupon c' hq hab
      exact Or.inr ⟨c, q, hq, by rw [e q hq]; rfl⟩

end DefectTQFT.FrobeniusNetwork

end
