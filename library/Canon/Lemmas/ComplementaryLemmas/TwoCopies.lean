import Canon.AlgebraicGeometry.RanSpace.DisjointLocus

/-!
# Two disjoint points of a Ran space

The curve is two copies of `Spec ℤ` over `Spec ℤ`.  Its Ran space has two points over `Spec ℤ`, the
first copy and the second, and these are disjoint.
-/

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry AlgebraicGeometry.Prestack AlgebraicGeometry.AffineScheme

noncomputable section

namespace ComplementaryLemmas.TwoCopies

/-- Two copies of `Spec ℤ` over `Spec ℤ`. -/
abbrev curve : Spec (.of ℤ) ⨿ Spec (.of ℤ) ⟶ Spec (.of ℤ) := coprod.desc (𝟙 _) (𝟙 _)

/-- `Spec ℤ` as an affine scheme over itself. -/
abbrev base : AffineOver (Spec (.of ℤ)) :=
  CostructuredArrow.mk (Y := AffineScheme.of (Spec (.of ℤ))) (𝟙 (Spec (.of ℤ)))

/-- The reduced scheme of `Spec ℤ` has a point. -/
instance : Nonempty (forgetToScheme.obj (reduction.obj base.left)) := by
  let R := (equivCommRingCat.functor.obj base.left).unop
  have : Nontrivial R :=
    (Scheme.ΓSpecIso (.of ℤ)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  have : Nontrivial (R ⧸ nilradical R) := Ideal.Quotient.nontrivial_iff.2 fun h ↦ by
    obtain ⟨n, hn⟩ := mem_nilradical.1 ((Ideal.eq_top_iff_one _).1 h)
    exact one_ne_zero ((one_pow n).symm.trans hn)
  change Nonempty (PrimeSpectrum (R ⧸ nilradical R))
  infer_instance

/-- The first copy, as a point of the curve. -/
def first : (redPointsOver curve).obj (op base) :=
  ⟨forgetToScheme.map (fromReduction.app base.left) ≫ base.hom ≫ coprod.inl, by
    rw [Category.assoc, Category.assoc, coprod.inl_desc, Category.comp_id]⟩

/-- The second copy, as a point of the curve. -/
def second : (redPointsOver curve).obj (op base) :=
  ⟨forgetToScheme.map (fromReduction.app base.left) ≫ base.hom ≫ coprod.inr, by
    rw [Category.assoc, Category.assoc, coprod.inr_desc, Category.comp_id]⟩

/-- The first copy and the second have no point in common. -/
theorem first_apply_ne_second_apply (s) : first.1 s ≠ second.1 s := by
  simp only [first, second, Scheme.Hom.comp_apply]
  exact inl_ne_inr _ _ _ _

/-- The two copies are different. -/
theorem first_ne_second : first ≠ second := fun h ↦
  first_apply_ne_second_apply (Classical.arbitrary _) (by rw [h])

/-- A single point of the curve, as a point of the Ran space. -/
def single (a : (redPointsOver curve).obj (op base)) : (ran curve).obj (op base) :=
  ⟨{a}, Set.finite_singleton a, Set.singleton_nonempty a⟩

/-- The two copies are disjoint. -/
theorem mem_ranDisj : (single second, single first) ∈ (ranDisj curve).obj (op base) := by
  rintro _ rfl _ rfl
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  have h₁ := congrArg (pullback.fst curve curve) ht
  have h₂ := congrArg (pullback.snd curve curve) ht
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.diagonal_fst,
    pullback.lift_fst] at h₁
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.diagonal_snd,
    pullback.lift_snd] at h₂
  exact first_apply_ne_second_apply s (h₂.symm.trans h₁)

/-- A copy is not disjoint from itself. -/
theorem not_mem_ranDisj (a : (redPointsOver curve).obj (op base)) :
    (single a, single a) ∉ (ranDisj curve).obj (op base) := by
  intro h
  obtain ⟨s⟩ : Nonempty (forgetToScheme.obj (reduction.obj base.left)) := inferInstance
  refine Set.disjoint_left.1 (h a rfl a rfl) ⟨s, rfl⟩ ⟨a.1 s, ?_⟩
  have e : a.1 ≫ pullback.diagonal curve = pullback.lift a.1 a.1 rfl :=
    pullback.hom_ext (by simp only [Category.assoc, pullback.diagonal_fst, pullback.lift_fst,
      Category.comp_id]) (by simp only [Category.assoc, pullback.diagonal_snd, pullback.lift_snd,
      Category.comp_id])
  rw [← Scheme.Hom.comp_apply, e]

end ComplementaryLemmas.TwoCopies

end
