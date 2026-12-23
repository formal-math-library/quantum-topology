import Canon.Lemmas.ComplementaryLemmas.CotangentVector.AffineSpace
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# The fibres of the cotangent bundle are irreducible

## Main results

* `ComplementaryLemmas.CotangentVector.isIrreducible_fiber`: the cotangent vectors at a rational point of a
  scheme locally of finite type over an infinite field form an irreducible set.
* `ComplementaryLemmas.CotangentVector.continuous_eval`: the members of an algebraic family of cotangent
  vectors depend continuously on the parameter.
-/

universe u

open CategoryTheory IsLocalRing AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace ComplementaryLemmas.CotangentVector

attribute [local instance] stalkAlgebra sectionAlgebra

variable {k : Type u} [Field k] {X Y : Over (Spec (.of k))}

/-- The members of an algebraic family of cotangent vectors depend continuously on the parameter. -/
theorem continuous_eval {g : X ⟶ Y} (ω : CovectorFamily g) :
    @Continuous _ _ (RationalPoint.zariskiTopology X) _
      fun x : RationalPoint X => (⟨x ≫ g, ω.eval x⟩ : CotangentVector Y) :=
  letI := RationalPoint.zariskiTopology X
  continuous_iff_isClosed.2 fun _ hN => isClosed_iff.1 hN X g ω

namespace AffineSpace

variable [IsAffine Y.left] {n : ℕ} (e : MvPolynomial (Fin n) k ≃ₐ[k] Γ(Y.left, ⊤))

include e in
/-- The rational points of affine space over an infinite field are dense. -/
theorem denseRange_image [Infinite k] :
    DenseRange (RationalPoint.image : RationalPoint Y → Y.left) := by
  refine dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ => ?_
  obtain ⟨_, ⟨_, ⟨h, rfl⟩, rfl⟩, hxh, hhU⟩ :=
    (isBasis_basicOpen Y.left).exists_subset_of_mem_open hx hU
  obtain ⟨f, rfl⟩ := e.surjective h
  obtain ⟨y, hy⟩ : ∃ y, MvPolynomial.eval y f ≠ 0 := by
    by_contra! h
    have hf : f = 0 := MvPolynomial.funext fun y => (h y).trans (map_zero _).symm
    rw [hf, map_zero, Scheme.basicOpen_zero] at hxh
    exact hxh
  refine ⟨_, hhU ?_, point e y, rfl⟩
  refine (Scheme.mem_basicOpen (U := ⊤) _ _ _ trivial).2 ?_
  rw [← RationalPoint.germValue_ne_zero_iff, RationalPoint.germValue_germ]
  exact fun h => hy ((valueHom_point e y f).symm.trans h)

end AffineSpace

/-- If the rational points of an irreducible scheme are dense, they form an irreducible space. -/
theorem isIrreducible_univ_of_denseRange [IrreducibleSpace X.left]
    (h : DenseRange (RationalPoint.image : RationalPoint X → X.left)) :
    @IsIrreducible _ (RationalPoint.zariskiTopology X) Set.univ := by
  let := RationalPoint.zariskiTopology X
  have : Nonempty (RationalPoint X) := h.nonempty_iff.2 inferInstance
  refine ⟨Set.univ_nonempty, ?_⟩
  rintro _ _ ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩ ⟨x, _, hx⟩ ⟨y, _, hy⟩
  obtain ⟨_, hz, z, rfl⟩ := dense_iff_inter_open.1 h _ (hU.inter hV)
    (nonempty_preirreducible_inter hU hV ⟨_, hx⟩ ⟨_, hy⟩)
  exact ⟨z, trivial, hz⟩

/-- A scheme locally of finite type over `k` has generators of functions near every point. -/
theorem exists_generators [LocallyOfFiniteType Y.hom] {V : Y.left.Opens} (hV : IsAffineOpen V) :
    ∃ (n : ℕ) (a : Fin n → Γ(Y.left, V)), Algebra.adjoin k (Set.range a) = ⊤ := by
  have : Algebra.FiniteType k Γ(Y.left, V) :=
    (Y.hom.finiteType_appLE (isAffineOpen_top _) hV le_top).comp
      (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (.of k)).inv.hom
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 this
  refine ⟨n, fun i => f (.X i), ?_⟩
  have h := congrArg (Subalgebra.map f) (MvPolynomial.adjoin_range_X (R := k) (σ := Fin n))
  rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top] at h
  exact h.trans ((AlgHom.range_eq_top _).2 hf)

/-- The cotangent vectors at a rational point of a scheme locally of finite type over an infinite
field form an irreducible set. -/
theorem isIrreducible_fiber [Infinite k] [LocallyOfFiniteType Y.hom] (y : RationalPoint Y) :
    IsIrreducible {v : CotangentVector Y | v.point = y} := by
  obtain ⟨V, hV, hy, -⟩ := exists_isAffineOpen_mem_and_subset (x := y.image) (U := ⊤) trivial
  obtain ⟨n, a, ha⟩ := exists_generators hV
  let X : Over (Spec (.of k)) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k))))
  let e : MvPolynomial (Fin n) k ≃ₐ[k] Γ(X.left, ⊤) := AffineSpace.sectionsEquiv _
  have : IsAffine X.left := inferInstanceAs (IsAffine (Spec (.of (MvPolynomial (Fin n) k))))
  have : IrreducibleSpace X.left :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum (MvPolynomial (Fin n) k)))
  let ω : CovectorFamily (toUnit X ≫ y) :=
    { domain := V
      mem_domain := fun x => by
        have h : (toUnit X).left x = closedPoint k := Subsingleton.elim (α := PrimeSpectrum k) _ _
        change y.left ((toUnit X).left x) ∈ V
        rwa [h]
      length := n
      function := a
      coefficient := fun i => e (.X i) }
  let := RationalPoint.zariskiTopology X
  convert (isIrreducible_univ_of_denseRange (AffineSpace.denseRange_image e)).image _
    (continuous_eval ω).continuousOn using 1
  have hx (x : RationalPoint X) : x ≫ toUnit X ≫ y = y := by
    rw [← Category.assoc, toUnit_unique (x ≫ toUnit X) (𝟙 _), Category.id_comp]
  ext ⟨z, ξ⟩
  constructor
  · intro hz
    have hz' : y = z := hz.symm
    subst hz'
    obtain ⟨c, rfl⟩ := exists_eq_sum_differentialAt_of_isAffineOpen hV (span_D_eq_top ha) y hy ξ
    refine ⟨AffineSpace.point e c, trivial, ?_⟩
    have h (w : RationalPoint Y) (hw : w = y) (hwV : w.image ∈ V) :
        (⟨w, ∑ i, c i • differentialAt (a i) w hwV⟩ : CotangentVector Y) =
          ⟨y, ∑ i, c i • differentialAt (a i) y hy⟩ := by
      subst hw
      rfl
    refine Eq.trans (congrArg (mk _) (Finset.sum_congr rfl fun i _ => ?_))
      (h _ (hx _) (ω.mem_domain (AffineSpace.point e c).image))
    exact congrArg (· • _) (congrFun ((AffineSpace.point e).symm_apply_apply c) i)
  · rintro ⟨x, -, h⟩
    exact (congrArg point h).symm.trans (hx x)

end ComplementaryLemmas.CotangentVector
