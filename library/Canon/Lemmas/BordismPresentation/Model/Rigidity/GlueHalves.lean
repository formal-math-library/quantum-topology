/-
The halves of gluings and disjoint unions.
-/
import Canon.Lemmas.BordismPresentation.Model.Fill.Products
import Canon.Lemmas.BordismPresentation.Model.Rigidity.HalfPieces
import Canon.Lemmas.Jordan.ArcChain

/-!
# Halves of glued bordisms

When halves of two pieces are discs whose rims consist of the ends and of the other halves, their
images in a gluing are discs whose rims consist of the outer ends, of the other half and of the
seam.  Discs glued along seam arcs one after the other form a disc again, with the seam arcs
leaving the rim.

## Main definitions

* `BordismPresentation.Rigidity.seamSet`: the seam of a gluing.

## Main results

* `isBallPair_union_seam`: two discs along a seam arc.
* `isBallPair_glueL`, `isBallPair_glueR`: the images of halves in a gluing.
* `mem_endsSet_sum_inl_iff`, `mem_endsSet_sum_inr_iff`: the ends of a disjoint union.
* `isBallPair_halfCircle`: half circles are arcs.
-/

open scoped Manifold ContDiff unitInterval
open Set Function BordismB Manifold BallCut
open BordismPresentation.Model (IsRealSet glueSet sumSet glueL_mem_glueSet glueR_mem_glueSet)

noncomputable section

namespace BordismPresentation.Rigidity

/-- A ball pair depends on the sphere only through its part in the ball. -/
theorem isBallPair_congr {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A T T' : Set X} (h : IsBallPair E A T)
    (hT : ∀ x ∈ A, x ∈ T ↔ x ∈ T') : IsBallPair E A T' := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun x => (hT x x.2).symm.trans (ha x)⟩

/-- **Two discs along a seam arc** form a disc; the arc leaves the rim. -/
theorem isBallPair_union_seam {X : Type*} [TopologicalSpace X] [T2Space X] {A B D T : Set X}
    (hA : IsBallPair ℂ A (T ∪ D)) (hB : IsBallPair ℂ B (T ∪ D)) (hD : IsBallPair ℝ D T)
    (hAB : A ∩ B = D) : IsBallPair ℂ (A ∪ B) T := by
  refine isBallPair_congr (Model.Fill.isBallPair_union_arc hA hB hD hAB (fun x => Or.inr)
    fun x => Or.inr) fun x hx => ?_
  have hDA : ∀ y ∈ D, y ∈ A := fun y hy => (hAB.symm.subset hy).1
  constructor
  · rintro ⟨h, hn⟩
    rcases h with ⟨-, h | h⟩ | ⟨-, h | h⟩
    exacts [h, not_not.1 fun h' => hn ⟨h, h'⟩, h, not_not.1 fun h' => hn ⟨h, h'⟩]
  · intro h
    refine ⟨hx.imp (fun ha => ⟨ha, .inl h⟩) fun hb => ⟨hb, .inl h⟩, fun hd => hd.2 h⟩

variable {m : ℕ} {M N P M' N' : ClosedOrientedManifold m}

/-- The seam of a gluing. -/
def seamSet (f : BordismB M N) (g : BordismB N P) : Set (glue f g).carrier :=
  range fun y => glueL f g (f.outCollar (halfLineMk 0, y))

/-- The seam seen from the second piece. -/
theorem seamSet_eq (f : BordismB M N) (g : BordismB N P) :
    seamSet f g = range fun y => glueR f g (g.inCollar (halfLineMk 0, y)) := by
  have h : ∀ y, glueL f g (f.outCollar (halfLineMk 0, y)) =
      glueR f g (g.inCollar (halfLineMk 0, y)) := fun y =>
    (glueInl_eq_glueInr_iff f g _ _).2 ⟨y, rfl, rfl⟩
  simp only [seamSet, h]

/-- A point of the first piece is on an outer end or on the seam exactly when it is on an end. -/
theorem glueL_mem_endsSet_iff {f : BordismB M N} {g : BordismB N P} (p : f.carrier) :
    glueL f g p ∈ endsSet (glue f g) ∪ seamSet f g ↔ p ∈ endsSet f := by
  constructor
  · rintro ((⟨x, hx⟩ | ⟨y, hy⟩) | ⟨y, hy⟩)
    · exact .inl ⟨x, injective_glueInl f g hx⟩
    · obtain ⟨z, hz, -⟩ := (glueInl_eq_glueInr_iff f g p _).1 hy.symm
      exact .inr ⟨z, hz.symm⟩
    · exact .inr ⟨y, injective_glueInl f g hy⟩
  · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
    exacts [.inl (.inl ⟨x, rfl⟩), .inr ⟨y, rfl⟩]

/-- A point of the second piece is on an outer end or on the seam exactly when it is on an end. -/
theorem glueR_mem_endsSet_iff {f : BordismB M N} {g : BordismB N P} (q : g.carrier) :
    glueR f g q ∈ endsSet (glue f g) ∪ seamSet f g ↔ q ∈ endsSet g := by
  rw [seamSet_eq]
  constructor
  · rintro ((⟨x, hx⟩ | ⟨y, hy⟩) | ⟨y, hy⟩)
    · obtain ⟨z, -, hz⟩ := (glueInl_eq_glueInr_iff f g _ q).1 hx
      exact .inl ⟨z, hz.symm⟩
    · exact .inr ⟨y, injective_glueInr f g hy⟩
    · exact .inl ⟨y, injective_glueInr f g hy⟩
  · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
    exacts [.inr ⟨x, rfl⟩, .inl (.inr ⟨y, rfl⟩)]

section Halves

variable {f : BordismB M N} {g : BordismB N P} {RM : Set M.carrier} {RN : Set N.carrier}
  {RP : Set P.carrier} {H : Set f.carrier} {H' : Set g.carrier}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A half of the first piece in a gluing: the rim gains the seam. -/
theorem isBallPair_glueL (hf : IsRealSet RM RN f H) (hg : IsRealSet RN RP g H') {A : Set f.carrier}
    (h : IsBallPair E A (endsSet f ∪ H)) :
    IsBallPair E (glueL f g '' A) ((endsSet (glue f g) ∪ glueSet H H') ∪ seamSet f g) := by
  refine isBallPair_congr (Model.Fill.isBallPair_image_of_injOn h
    (isGluing_glueL_glueR f g).continuous_left.continuousOn (injective_glueInl f g).injOn) ?_
  rintro _ ⟨p, hp, rfl⟩
  refine Iff.trans (injective_glueInl f g).mem_set_image ?_
  rw [union_right_comm, mem_union (glueL f g p), glueL_mem_endsSet_iff,
    glueL_mem_glueSet hf hg]
  exact ⟨fun h' => h'.2, fun h' => ⟨hp, h'⟩⟩

/-- A half of the second piece in a gluing: the rim gains the seam. -/
theorem isBallPair_glueR (hf : IsRealSet RM RN f H) (hg : IsRealSet RN RP g H') {A : Set g.carrier}
    (h : IsBallPair E A (endsSet g ∪ H')) :
    IsBallPair E (glueR f g '' A) ((endsSet (glue f g) ∪ glueSet H H') ∪ seamSet f g) := by
  refine isBallPair_congr (Model.Fill.isBallPair_image_of_injOn h
    (isGluing_glueL_glueR f g).continuous_right.continuousOn (injective_glueInr f g).injOn) ?_
  rintro _ ⟨q, hq, rfl⟩
  refine Iff.trans (injective_glueInr f g).mem_set_image ?_
  rw [union_right_comm, mem_union (glueR f g q), glueR_mem_endsSet_iff,
    glueR_mem_glueSet hf hg]
  exact ⟨fun h' => h'.2, fun h' => ⟨hq, h'⟩⟩

end Halves

/-- The ends of a disjoint union in its first summand. -/
theorem mem_endsSet_sum_inl_iff {f : BordismB M N} {g : BordismB M' N'} (p : f.carrier) :
    (Sum.inl p : (f.sum g).carrier) ∈ endsSet (f.sum g) ↔ p ∈ endsSet f := by
  constructor
  · rintro (⟨x | x, hx⟩ | ⟨y | y, hy⟩)
    exacts [.inl ⟨x, Sum.inl.inj hx⟩, absurd hx Sum.inr_ne_inl, .inr ⟨y, Sum.inl.inj hy⟩,
      absurd hy Sum.inr_ne_inl]
  · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
    exacts [.inl ⟨.inl x, rfl⟩, .inr ⟨.inl y, rfl⟩]

/-- The ends of a disjoint union in its second summand. -/
theorem mem_endsSet_sum_inr_iff {f : BordismB M N} {g : BordismB M' N'} (q : g.carrier) :
    (Sum.inr q : (f.sum g).carrier) ∈ endsSet (f.sum g) ↔ q ∈ endsSet g := by
  constructor
  · rintro (⟨x | x, hx⟩ | ⟨y | y, hy⟩)
    exacts [absurd hx Sum.inl_ne_inr, .inl ⟨x, Sum.inr.inj hx⟩, absurd hy Sum.inl_ne_inr,
      .inr ⟨y, Sum.inr.inj hy⟩]
  · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
    exacts [.inl ⟨.inr x, rfl⟩, .inr ⟨.inr y, rfl⟩]

/-- The ends of the cylinder over the circle. -/
theorem endsSet_cylinder : endsSet (cylinder circle) =
    {c | (cylinderDiffeomorph circle c).1 = 0 ∨ (cylinderDiffeomorph circle c).1 = 1} := by
  ext c
  constructor
  · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact .inl (congrArg Prod.fst (cylinderDiffeomorph_inCollar_zero x))
    · exact .inr (congrArg Prod.fst (cylinderDiffeomorph_outCollar_zero y))
  · rintro (h | h)
    · exact .inl ⟨(cylinderDiffeomorph circle c).2, (cylinderDiffeomorph circle).injective
        ((cylinderDiffeomorph_inCollar_zero _).trans (Prod.ext h.symm rfl))⟩
    · exact .inr ⟨(cylinderDiffeomorph circle c).2, (cylinderDiffeomorph circle).injective
        ((cylinderDiffeomorph_outCollar_zero _).trans (Prod.ext h.symm rfl))⟩

/-- The halves of the cylinder over the circle, with the rim in terms of its ends. -/
theorem isBallPair_cylinderHalf (b : Bool) :
    IsBallPair ℂ (Model.segmentSet (halfCircle b))
      (endsSet (cylinder circle) ∪ Model.segmentSet (halfCircle (!b))) :=
  endsSet_cylinder ▸ isBallPair_segmentSet_halfCircle b

/-- A half circle is an arc whose ends are its points on the other half. -/
theorem isBallPair_halfCircle (b : Bool) : IsBallPair ℝ (halfCircle b) (halfCircle (!b)) := by
  let f : circle.carrier → ℝ := fun w => (circleVal w).re
  have hclosed : IsClosed (halfPlane b) := by
    cases b
    exacts [isClosed_le Complex.continuous_im continuous_const,
      isClosed_le continuous_const Complex.continuous_im]
  have hsq : ∀ w, (circleVal w).re * (circleVal w).re + (circleVal w).im * (circleVal w).im = 1 :=
    fun w => by
    have e : Complex.normSq (circleVal w) = 1 := Circle.normSq_coe _
    rwa [Complex.normSq_apply] at e
  have hseg : IsBallPair ℝ (Metric.closedBall (0 : ℝ) 1) {x : ℝ | ‖x‖ = 1} :=
    ⟨Homeomorph.refl _, fun _ => Iff.rfl⟩
  refine isBallPair_of_injOn (hclosed.preimage continuous_circleVal).isCompact
    (Complex.continuous_re.comp continuous_circleVal).continuousOn (f := f)
    (fun v hv w hw h => eq_of_re_eq hv hw h) ?_ (fun w hw => ?_) hseg
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨w, -, rfl⟩
      exact mem_closedBall_zero_iff.2
        ((Complex.abs_re_le_norm (circleVal w)).trans (Circle.norm_coe _).le)
    · have hx' := abs_le.1 (mem_closedBall_zero_iff.1 hx)
      let s : ℝ := if b then 1 else -1
      have hs : 0 ≤ 1 - x ^ 2 := by nlinarith
      let w : Circle := ⟨⟨x, s * √(1 - x ^ 2)⟩, by
        rw [Submonoid.unitSphere, ← Submonoid.mem_carrier]
        refine mem_sphere_zero_iff_norm.2 ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_)
        rw [Complex.sq_norm, Complex.normSq_apply]
        have := Real.sq_sqrt hs
        cases b <;> simp only [s, if_true, Bool.false_eq_true, if_false] <;> nlinarith⟩
      refine ⟨w, ?_, rfl⟩
      have := Real.sqrt_nonneg (1 - x ^ 2)
      show circleVal w ∈ halfPlane b
      cases b <;> simp [w, s, halfPlane, circleVal, this]
  · show circleVal w ∈ halfPlane (!b) ↔ ‖(circleVal w).re‖ = 1
    rw [mem_halfPlane_not_iff hw, Real.norm_eq_abs, abs_eq zero_le_one,
      ← mul_self_eq_one_iff]
    have := hsq w
    exact ⟨fun h => by rw [h] at this; linarith, fun h => mul_self_eq_zero.1 (by linarith)⟩

end BordismPresentation.Rigidity
