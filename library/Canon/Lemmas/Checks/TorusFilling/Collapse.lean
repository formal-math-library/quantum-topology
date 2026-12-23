/-
Filling a boundary made of circles, and collapsing the circles.
-/
import Canon.Lemmas.TopManifold.CollarInterior
import Mathlib.Topology.Homotopy.Basic

/-!
# Filling the circles of a boundary

Let `X` be a compact manifold whose boundary is a product `A × S¹`.  The discs of `D² × A` can be
pasted in along the circles `{a} × S¹`, or these circles can be collapsed to points.  Both give
the same space: the discs are swallowed by a collar of the boundary.

* `exists_filling`: the space with the circles collapsed is a quotient of the disjoint union of
  `X` and `D² × A` by the pasting of the boundary, the centre of a disc being the image of its
  circle.
-/

open Set Topology Metric TopManifold
open scoped unitInterval

noncomputable section

namespace Checks.TorusFilling

/-- The closed unit disc. -/
abbrev Disc : Type :=
  closedBall (0 : ℂ) 1

/-- A point of the unit circle as a point of the disc. -/
def rim : C(Circle, Disc) :=
  ⟨fun u => ⟨u, mem_closedBall_zero_iff.2 u.norm_coe.le⟩, by fun_prop⟩

/-- The centre of the disc. -/
def centre : Disc :=
  ⟨0, mem_closedBall_self zero_le_one⟩

/-- The norm of a point given by polar coordinates. -/
theorem norm_polar (r : I) (u : Circle) : ‖((r : ℝ) : ℂ) * u‖ = r := by
  rw [norm_mul, u.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg r.2.1]

/-- Polar coordinates of the disc. -/
def polar : C(I × Circle, Disc) :=
  ⟨fun p => ⟨(p.1 : ℝ) * p.2, mem_closedBall_zero_iff.2 ((norm_polar p.1 p.2).trans_le p.1.2.2)⟩,
    by fun_prop⟩

/-- Every point of the disc has polar coordinates. -/
theorem polar_surjective : Function.Surjective polar := fun z =>
  ⟨(⟨‖(z : ℂ)‖, norm_nonneg _, mem_closedBall_zero_iff.1 z.2⟩, Circle.exp (Complex.arg z)),
    Subtype.ext (Complex.norm_mul_exp_arg_mul_I z)⟩

/-- Polar coordinates are unique but for the angle of the centre. -/
theorem polar_eq_iff {r s : I} {u v : Circle} :
    polar (r, u) = polar (s, v) ↔ r = s ∧ (r = 0 ∨ u = v) := by
  have h0 : polar (r, u) = polar (s, v) ↔ ((r : ℝ) : ℂ) * u = ((s : ℝ) : ℂ) * v :=
    Subtype.ext_iff
  rw [h0]
  constructor
  · intro h
    have hr : r = s := Subtype.ext (by rw [← norm_polar r u, h, norm_polar])
    subst hr
    exact ⟨rfl, or_iff_not_imp_left.2 fun hr => Subtype.ext (mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 fun h => hr (Subtype.ext h)) h)⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · simp
    · rfl

/-- The rim consists of the points of radius one. -/
theorem polar_one (u : Circle) : polar (1, u) = rim u :=
  Subtype.ext (by simp [polar, rim])

/-- The point of radius zero is the centre. -/
theorem polar_zero (u : Circle) : polar (0, u) = centre :=
  Subtype.ext (by simp [polar, centre])

variable {n : ℕ} [NeZero n] {X A C : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace A] [CompactSpace A] [T2Space A] [TopologicalSpace C]

/-- **A compact manifold with a collar added to its boundary is the manifold again**: the lower
ends of the collar go to the boundary, and the manifold itself is moved by a map that is homotopic
to the identity. -/
theorem exists_absorbed_collar (hX : IsTopologicalManifold n X) :
    ∃ e : underGraph (boundary n X) (fun _ => -1) ≃ₜ X,
      (∀ z : underGraph (boundary n X) fun _ => -1, z.1.1 ∈ boundary n X → z.1.2 = -1 →
        e z = z.1.1) ∧
      ∃ i : C(X, X), (∀ x, i x = e ⟨(x, 0), Or.inl rfl⟩) ∧ i.Homotopic (ContinuousMap.id X) := by
  have : T2Space X := hX.t2Space
  obtain ⟨G, hG0, hG1, -⟩ := exists_push_off_boundary hX
  let r : C(X, X) := ⟨fun x => G (x, 1), by fun_prop⟩
  have hr : (ContinuousMap.id X).Homotopic r :=
    ⟨⟨⟨fun p => G (p.2, p.1), by fun_prop⟩, hG0, fun x => rfl⟩⟩
  obtain ⟨e, he, hf⟩ := exists_homeomorph_underGraph_fixing hX (f := fun _ => -1)
    continuous_const (fun _ => by norm_num) (isCompact_range r.continuous).isClosed
    (by rintro _ ⟨⟨x, rfl⟩, hx⟩; exact absurd hx (hG1 x))
  let i : C(X, X) := ⟨fun x => e ⟨(x, 0), Or.inl rfl⟩, e.continuous.comp (by fun_prop)⟩
  have hir : i.Homotopic (i.comp r) := (ContinuousMap.Homotopic.refl i).comp hr
  rw [show i.comp r = r from ContinuousMap.ext fun x => hf _ ⟨x, rfl⟩] at hir
  exact ⟨e, he, i, fun x => rfl, hir.trans hr.symm⟩

/-- **Filling and collapsing.**  Let the boundary of a compact manifold `X` be the image of an
embedding `h` of `A × S¹`, and let `c` collapse the circles `h (a, S¹)` and identify nothing
else.  Then the target of `c` is obtained from the disjoint union of `X` and `D² × A` by pasting
`h (a, u)` to `(u, a)`: the map `F` is onto, it is injective on either piece and identifies
points of different pieces as prescribed.  The centres of the discs go to the images of the
circles, and on `X` the map `F` is homotopic to `c`. -/
theorem exists_filling (hX : IsTopologicalManifold n X) (h : C(A × Circle, X))
    (hi : Function.Injective h) (hr : range h = boundary n X) (c : C(X, C))
    (hs : Function.Surjective c)
    (hc : ∀ x y, c x = c y ↔ x = y ∨ ∃ a u v, h (a, u) = x ∧ h (a, v) = y) :
    ∃ F : C(X ⊕ Disc × A, C), Function.Surjective F ∧
      (∀ x y, F (Sum.inl x) = F (Sum.inl y) → x = y) ∧
      (∀ p q, F (Sum.inr p) = F (Sum.inr q) → p = q) ∧
      (∀ x z a, F (Sum.inl x) = F (Sum.inr (z, a)) ↔ ∃ u, h (a, u) = x ∧ rim u = z) ∧
      (∀ a u, F (Sum.inr (centre, a)) = c (h (a, u))) ∧
      (F.comp ⟨Sum.inl, continuous_inl⟩).Homotopic c := by
  have hm : ∀ p, h p ∈ boundary n X := fun p => hr ▸ mem_range_self p
  obtain ⟨e, he, i, hi0, hi1⟩ := exists_absorbed_collar hX
  let top : C(X, underGraph (boundary n X) fun _ => -1) :=
    ⟨fun x => ⟨(x, 0), Or.inl rfl⟩, by fun_prop⟩
  let side : C((I × Circle) × A, underGraph (boundary n X) fun _ => -1) :=
    ⟨fun p => ⟨(h (p.2, p.1.2), (p.1.1 : ℝ) - 1),
      Or.inr ⟨hm _, by linarith [p.1.1.2.1], by linarith [p.1.1.2.2]⟩⟩, by fun_prop⟩
  have hside : ∀ r u a s v b, side ((r, u), a) = side ((s, v), b) ↔ r = s ∧ u = v ∧ a = b := by
    intro r u a s v b
    refine ⟨fun H => ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
    obtain ⟨h1, h2⟩ := Prod.mk_inj.1 (congrArg Subtype.val H)
    obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 (hi h1)
    exact ⟨Subtype.ext (sub_left_injective h2), rfl, rfl⟩
  have htop : ∀ x r u a, top x = side ((r, u), a) ↔ r = 1 ∧ h (a, u) = x := by
    intro x r u a
    refine ⟨fun H => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk_inj.1 (congrArg Subtype.val H)
      exact ⟨Subtype.ext (sub_eq_zero.1 h2.symm), h1.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact Subtype.ext (Prod.ext rfl (sub_self (1 : ℝ)).symm)
  have he' : ∀ a u, e (side ((0, u), a)) = h (a, u) := fun a u => he _ (hm _) (zero_sub 1)
  have hce : ∀ z w, c (e z) = c (e w) ↔
      z = w ∨ ∃ a u v, side ((0, u), a) = z ∧ side ((0, v), a) = w := by
    intro z w
    simp only [hc, e.injective.eq_iff, ← he']
  let P : C((I × Circle) × A, Disc × A) := polar.prodMap (ContinuousMap.id A)
  have hP : IsQuotientMap P := P.continuous.isClosedMap.isQuotientMap P.continuous
    (polar_surjective.prodMap Function.surjective_id)
  let ce : C(underGraph (boundary n X) fun _ => -1, C) := c.comp e
  have hf : Function.FactorsThrough (ce.comp side) P := by
    rintro ⟨⟨r, u⟩, a⟩ ⟨⟨s, v⟩, b⟩ H
    obtain ⟨h1, h2⟩ := Prod.mk_inj.1 H
    obtain rfl : a = b := h2
    obtain ⟨rfl, rfl | rfl⟩ := polar_eq_iff.1 h1
    · exact (hce _ _).2 (Or.inr ⟨a, u, v, rfl, rfl⟩)
    · rfl
  let G : C(Disc × A, C) := hP.lift (ce.comp side) hf
  have hG : ∀ p, G (P p) = c (e (side p)) := fun p =>
    congrArg (fun k : C((I × Circle) × A, C) => k p) (hP.lift_comp (ce.comp side) hf)
  refine ⟨⟨Sum.elim (ce.comp top) G, by fun_prop⟩, fun y => ?_, fun x y H => ?_, fun p q H => ?_,
    fun x z a => ?_, fun a u => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := hs y
    obtain ⟨⟨⟨x, t⟩, hx⟩, rfl⟩ := e.surjective x
    rcases hx with h0 | ⟨hb, h1, h2⟩
    · obtain rfl : t = 0 := h0
      exact ⟨Sum.inl x, rfl⟩
    · obtain ⟨⟨a, u⟩, rfl⟩ := hr.symm ▸ hb
      have ht : t + 1 ∈ Icc (0 : ℝ) 1 :=
        ⟨neg_le_iff_add_nonneg.1 h1, (add_le_add_left h2 1).trans_eq (zero_add 1)⟩
      refine ⟨Sum.inr (P ((⟨t + 1, ht⟩, u), a)), (hG _).trans (congrArg _ (congrArg e ?_))⟩
      exact Subtype.ext (Prod.ext rfl (add_sub_cancel_right t 1))
  · rcases (hce (top x) (top y)).1 H with H | ⟨a, u, v, H, -⟩
    · exact congrArg (fun z => z.1.1) H
    · exact absurd ((htop _ _ _ _).1 H.symm).1 zero_ne_one
  · obtain ⟨⟨⟨r, u⟩, a⟩, rfl⟩ := hP.surjective p
    obtain ⟨⟨⟨s, v⟩, b⟩, rfl⟩ := hP.surjective q
    rcases (hce _ _).1 ((hG _).symm.trans (H.trans (hG _))) with H | ⟨d, x, y, h1, h2⟩
    · obtain ⟨rfl, rfl, rfl⟩ := (hside _ _ _ _ _ _).1 H
      rfl
    · obtain ⟨rfl, -, rfl⟩ := (hside _ _ _ _ _ _).1 h1
      obtain ⟨rfl, -, rfl⟩ := (hside _ _ _ _ _ _).1 h2
      exact Prod.ext (polar_eq_iff.2 ⟨rfl, Or.inl rfl⟩) rfl
  · constructor
    · intro H
      obtain ⟨⟨r, u⟩, rfl⟩ := polar_surjective z
      rcases (hce (top x) _).1 (H.trans (hG ((r, u), a))) with H | ⟨d, y, y', H, -⟩
      · obtain ⟨rfl, rfl⟩ := (htop _ _ _ _).1 H
        exact ⟨u, rfl, (polar_one u).symm⟩
      · exact absurd ((htop _ _ _ _).1 H.symm).1 zero_ne_one
    · rintro ⟨u, rfl, rfl⟩
      refine Eq.trans ?_ ((hG ((1, u), a)).symm.trans (congrArg (fun z => G (z, a)) (polar_one u)))
      exact congrArg (fun z => c (e z)) ((htop _ _ _ _).2 ⟨rfl, rfl⟩)
  · refine (congrArg (fun z => G (z, a)) (polar_zero u).symm).trans ((hG ((0, u), a)).trans ?_)
    exact congrArg c (he' a u)
  · have hci := (ContinuousMap.Homotopic.refl c).comp hi1
    rw [show c.comp i = c.comp ((e : C(_, X)).comp top) from
      ContinuousMap.ext fun x => congrArg c (hi0 x)] at hci
    exact hci

end Checks.TorusFilling

end
