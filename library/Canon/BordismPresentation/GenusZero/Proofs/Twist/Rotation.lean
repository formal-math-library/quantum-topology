/-
Rotations of a round annulus of the plane, carried to a space by an injective map.
-/
import Canon.BordismPresentation.GenusZero.Proofs.Twist.Chart
import Canon.Surface.PlanarModel
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Carried rotations of a round annulus

* `BordismPresentation.Twist.rotate a f`: the point at distance `ρ` from `a` is turned about `a`
  by the angle `f ρ`.
* `BordismPresentation.Twist.carry ψ a r s f`: this rotation of the annulus
  `r ≤ ‖z - a‖ ≤ s` read through `ψ`, and the identity elsewhere; angles that are whole turns on
  the two circles give homeomorphisms, composed by adding angles.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Function

noncomputable section

namespace BordismPresentation.Twist

/-- The round annulus about `a` between the radii `r` and `s`. -/
def annulus (a : ℂ) (r s : ℝ) : Set ℂ :=
  {z | r ≤ ‖z - a‖ ∧ ‖z - a‖ ≤ s}

/-- The point at distance `ρ` from `a` is turned about `a` by the angle `f ρ`. -/
def rotate (a : ℂ) (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  a + (z - a) * Complex.exp ((f ‖z - a‖ : ℝ) * Complex.I)

/-- A rotation keeps the distance to its centre. -/
theorem norm_rotate_sub (a : ℂ) (f : ℝ → ℝ) (z : ℂ) : ‖rotate a f z - a‖ = ‖z - a‖ := by
  simp [rotate, Complex.norm_exp_ofReal_mul_I]

/-- Rotations about one centre compose by adding their angles. -/
theorem rotate_rotate (a : ℂ) (f g : ℝ → ℝ) (z : ℂ) :
    rotate a f (rotate a g z) = rotate a (f + g) z := by
  unfold rotate
  rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_assoc,
    ← Complex.exp_add, Pi.add_apply]
  push_cast
  ring_nf

/-- The rotation by no angle is the identity. -/
theorem rotate_zero (a z : ℂ) : rotate a 0 z = z := by
  simp [rotate]

/-- The rotation by a whole number of turns is the identity. -/
theorem rotate_eq_self {a z : ℂ} {f : ℝ → ℝ} (h : Circle.exp (f ‖z - a‖) = 1) :
    rotate a f z = z := by
  have h' : Complex.exp ((f ‖z - a‖ : ℝ) * Complex.I) = 1 :=
    (Circle.coe_exp _).symm.trans ((congrArg Subtype.val h).trans Circle.coe_one)
  simp [rotate, h']

/-- A rotation maps each annulus about its centre into itself. -/
theorem rotate_mem_annulus {a z : ℂ} {r s : ℝ} (f : ℝ → ℝ) (hz : z ∈ annulus a r s) :
    rotate a f z ∈ annulus a r s := by
  simpa [annulus, norm_rotate_sub] using hz

/-- A closed annulus is compact. -/
theorem isCompact_annulus (a : ℂ) (r s : ℝ) : IsCompact (annulus a r s) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall (x := a)
    (r := s)).subset fun z hz => by simpa [dist_eq_norm] using hz.2)
  exact (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)

variable {S : Type*}

open Classical in
/-- The rotation of the annulus read through `ψ`, and the identity elsewhere. -/
def carry (ψ : ℂ → S) (a : ℂ) (r s : ℝ) (f : ℝ → ℝ) (x : S) : S :=
  if x ∈ ψ '' annulus a r s then ψ (rotate a f (invFunOn ψ (annulus a r s) x)) else x

variable {ψ : ℂ → S} {a : ℂ} {r s : ℝ}

/-- On the annulus the carried rotation is the rotation. -/
theorem carry_apply (hi : InjOn ψ (annulus a r s)) (f : ℝ → ℝ) {z : ℂ}
    (hz : z ∈ annulus a r s) : carry ψ a r s f (ψ z) = ψ (rotate a f z) := by
  rw [carry, if_pos (mem_image_of_mem ψ hz), hi.leftInvOn_invFunOn hz]

/-- Off the annulus the carried rotation is the identity. -/
theorem carry_of_notMem (f : ℝ → ℝ) {x : S} (hx : x ∉ ψ '' annulus a r s) :
    carry ψ a r s f x = x :=
  if_neg hx

/-- Carried rotations compose by adding their angles. -/
theorem carry_carry (hi : InjOn ψ (annulus a r s)) (f g : ℝ → ℝ) (x : S) :
    carry ψ a r s f (carry ψ a r s g x) = carry ψ a r s (f + g) x := by
  by_cases hx : x ∈ ψ '' annulus a r s
  · obtain ⟨z, hz, rfl⟩ := hx
    rw [carry_apply hi g hz, carry_apply hi f (rotate_mem_annulus g hz), rotate_rotate,
      carry_apply hi _ hz]
  · rw [carry_of_notMem g hx, carry_of_notMem f hx, carry_of_notMem _ hx]

/-- The carried rotation by no angle is the identity. -/
theorem carry_zero (hi : InjOn ψ (annulus a r s)) (x : S) : carry ψ a r s 0 x = x := by
  by_cases hx : x ∈ ψ '' annulus a r s
  · obtain ⟨z, hz, rfl⟩ := hx
    rw [carry_apply hi _ hz, rotate_zero]
  · exact carry_of_notMem _ hx

variable [TopologicalSpace S] [T2Space S]

/-- A family of carried rotations is continuous when they are whole turns on the two circles and
the open annulus read through `ψ` is open. -/
theorem continuous_carry_family {P : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]
    (hc : ContinuousOn ψ (annulus a r s)) (hi : InjOn ψ (annulus a r s))
    (hopen : IsOpen (ψ '' {z | r < ‖z - a‖ ∧ ‖z - a‖ < s})) (F : P → ℝ → ℝ)
    (hF : Continuous fun p : P × ℝ => F p.1 p.2)
    (hr : ∀ p, Circle.exp (F p r) = 1) (hs : ∀ p, Circle.exp (F p s) = 1) :
    Continuous fun p : P × S => carry ψ a r s (F p.1) p.2 := by
  set K := annulus a r s
  set O : Set ℂ := {z | r < ‖z - a‖ ∧ ‖z - a‖ < s}
  have hK : IsCompact K := isCompact_annulus a r s
  have hrot : ContinuousOn (fun p : P × ℂ => (p.1, ψ (rotate a (F p.1) p.2))) (univ ×ˢ K) := by
    refine continuousOn_fst.prodMk (hc.comp ?_ fun p hp => rotate_mem_annulus _ hp.2)
    refine Continuous.continuousOn ?_
    show Continuous fun p : P × ℂ =>
      a + (p.2 - a) * Complex.exp ((F p.1 ‖p.2 - a‖ : ℝ) * Complex.I)
    have h1 : Continuous fun p : P × ℂ => F p.1 ‖p.2 - a‖ :=
      hF.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const).norm)
    fun_prop
  -- the two closed sets: the annulus and the complement of the open annulus
  have hA : IsClosed ((univ : Set P) ×ˢ (ψ '' K)) :=
    isClosed_univ.prod (hK.image_of_continuousOn hc).isClosed
  have hB : IsClosed ((univ : Set P) ×ˢ (ψ '' O)ᶜ) := isClosed_univ.prod hopen.isClosed_compl
  have hu : ((univ : Set P) ×ˢ (ψ '' K)) ∪ ((univ : Set P) ×ˢ (ψ '' O)ᶜ) = univ := by
    refine eq_univ_of_forall fun p => ?_
    by_cases h : p.2 ∈ ψ '' O
    · exact Or.inl ⟨trivial, image_mono (show O ⊆ K from fun z hz => ⟨hz.1.le, hz.2.le⟩) h⟩
    · exact Or.inr ⟨trivial, h⟩
  rw [← continuousOn_univ, ← hu]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
  · -- on the annulus: a quotient of a compact set
    have hq : Continuous fun p : P × K => (p.1, ψ p.2) :=
      continuous_fst.prodMk (hc.domRestrict.comp continuous_snd)
    let q : P × K → ↥((univ : Set P) ×ˢ (ψ '' K)) := fun p =>
      ⟨(p.1, ψ p.2), trivial, mem_image_of_mem ψ p.2.2⟩
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    have hqs : Surjective q := by
      intro y
      obtain ⟨z, hz, he⟩ := y.2.2
      exact ⟨(y.1.1, ⟨z, hz⟩), Subtype.ext (Prod.ext rfl he)⟩
    have hqc : Continuous q := hq.subtype_mk _
    refine continuousOn_iff_continuous_domRestrict.2
      ((hqc.isClosedMap.isQuotientMap hqc hqs).continuous_iff.2 ?_)
    have h2 : Continuous fun p : P × K => ψ (rotate a (F p.1) p.2) :=
      continuous_snd.comp (hrot.comp_continuous
        (f := fun p : P × K => (p.1, (p.2 : ℂ)))
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        fun p => ⟨trivial, p.2.2⟩)
    exact h2.congr fun p => (carry_apply hi _ p.2.2).symm
  · -- off the open annulus: the identity
    refine continuousOn_snd.congr fun p hp => ?_
    by_cases h : p.2 ∈ ψ '' K
    · obtain ⟨z, hz, he⟩ := h
      rw [← he, carry_apply hi _ hz, rotate_eq_self]
      by_cases h1 : ‖z - a‖ = r
      · rw [h1]; exact hr _
      by_cases h2 : ‖z - a‖ = s
      · rw [h2]; exact hs _
      exact absurd ⟨z, ⟨lt_of_le_of_ne hz.1 (Ne.symm h1), lt_of_le_of_ne hz.2 h2⟩, he⟩ hp.2
    · exact carry_of_notMem _ h

/-- A carried rotation by whole turns on the two circles is continuous. -/
theorem continuous_carry (hc : ContinuousOn ψ (annulus a r s)) (hi : InjOn ψ (annulus a r s))
    (hopen : IsOpen (ψ '' {z | r < ‖z - a‖ ∧ ‖z - a‖ < s})) {f : ℝ → ℝ} (hf : Continuous f)
    (hr : Circle.exp (f r) = 1) (hs : Circle.exp (f s) = 1) :
    Continuous (carry ψ a r s f) :=
  (continuous_carry_family (P := Unit) hc hi hopen (fun _ => f) (hf.comp continuous_snd)
    (fun _ => hr) fun _ => hs).comp ((continuous_const (y := ())).prodMk continuous_id)

/-- The homeomorphism of a carried rotation. -/
def carryHomeo (hc : ContinuousOn ψ (annulus a r s)) (hi : InjOn ψ (annulus a r s))
    (hopen : IsOpen (ψ '' {z | r < ‖z - a‖ ∧ ‖z - a‖ < s})) (f : ℝ → ℝ) (hf : Continuous f)
    (hr : Circle.exp (f r) = 1) (hs : Circle.exp (f s) = 1) : S ≃ₜ S where
  toFun := carry ψ a r s f
  invFun := carry ψ a r s (-f)
  left_inv x := by rw [carry_carry hi, neg_add_cancel, carry_zero hi]
  right_inv x := by rw [carry_carry hi, add_neg_cancel, carry_zero hi]
  continuous_toFun := continuous_carry hc hi hopen hf hr hs
  continuous_invFun := continuous_carry hc hi hopen hf.neg
    (by rw [Pi.neg_apply, Circle.exp_neg, hr, inv_one])
    (by rw [Pi.neg_apply, Circle.exp_neg, hs, inv_one])

/-- The model turn is a rotation. -/
theorem rotate_profile (θ : ℝ) (a : ℂ) (r s : ℝ) :
    rotate a (fun ρ => θ * Surface.Planar.profile r s ρ) = Surface.Planar.turn a θ r s :=
  rfl

end BordismPresentation.Twist
