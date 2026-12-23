/-
Spaces whose fundamental group is the split extension of the integers by a module.
-/
import Canon.Lemmas.Alexander.TorusBundleSpace
import Canon.Lemmas.Links3.SimplicialSet.NerveEdge
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The classifying space of a split extension

Let `M` be a module over `ℤ[T;T⁻¹]` on which `T - 1` acts surjectively.  The classifying space of
`M ⋊ ℤ` has infinite cyclic first homology, and the commutator subgroup of its fundamental group is
`M`.  This file does not use Alexander modules; the Alexander polynomials of these spaces are
computed in `Canon.Lemmas.Alexander.SplitSpacePolynomial`.

## Main definitions and results

* `Alexander.nonempty_fundamentalGroup_nerveClassifyingSpace`: the fundamental group of the
  classifying space of a group.
* `Alexander.SplitSpace M`: the classifying space of `M ⋊ ℤ`.
* `Alexander.nonempty_commutator_mulEquiv`: the commutator subgroup of its fundamental group.
* `Alexander.ThreeModule`: the module with three elements on which `T` acts as `-1`.
-/

universe u

open AlgebraicTopology CategoryTheory LaurentPolynomial SemidirectProduct

namespace Alexander

/-- The classifying space of a group is path connected. -/
instance pathConnectedSpace_nerveClassifyingSpace (G : Type u) [Group G] :
    PathConnectedSpace (nerveClassifyingSpace G).right :=
  SSet.pathConnectedSpace_toTop (v := Checks.ClassifyingSpace.vertex G) fun _ =>
    ⟨SSet.constSimplex (Checks.ClassifyingSpace.vertex G) 1,
      Checks.ClassifyingSpace.eq_vertex G _,
      (Checks.ClassifyingSpace.eq_vertex G _).trans (Checks.ClassifyingSpace.eq_vertex G _).symm⟩

/-- The fundamental group of the classifying space of a group is the group. -/
theorem nonempty_fundamentalGroup_nerveClassifyingSpace (G : Type u) [Group G]
    (x : (nerveClassifyingSpace G).right) :
    Nonempty (FundamentalGroup (nerveClassifyingSpace G).right x ≃* G) := by
  have : SSet.KanComplex (nerve (SingleObj G)) := HigherCat.kanComplex_nerve_of_groupoid _
  let f := MonoidHom.mk' (fun g : G => SSet.sphereClass
    ⟨_, Published3.isSphere_yonedaEquiv (Published3.nerveEdge g)⟩)
    Published3.sphereClass_nerveEdge_mul
  have hf : Function.Surjective f := fun a => by
    obtain ⟨s, rfl⟩ := SSet.exists_sphereClass_eq a
    exact ⟨ComposableArrows.map' s.1 0 1,
      congrArg SSet.sphereClass (Subtype.ext (Published3.nerve_ext (Published3.map'_nerveEdge _)))⟩
  let e := MulEquiv.ofBijective f ⟨Published3.sphereClass_nerveEdge_injective, hf⟩
  exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x _).trans
    (HomotopyGroup.pi1MulEquivFundamentalGroup.symm.trans e.symm)⟩

section Space

variable (M : Type u) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]

/-- The classifying space of the semidirect product `M ⋊ ℤ` in which `n : ℤ` acts on `M` as
multiplication by `T ^ n`. -/
noncomputable abbrev SplitSpace : Type u :=
  (nerveClassifyingSpace (Multiplicative M ⋊[monomialAut M] Multiplicative ℤ)).right

variable {M}

/-- If `T - 1` acts surjectively on `M`, the commutator subgroup of the fundamental group of the
classifying space of `M ⋊ ℤ` is isomorphic to `M`. -/
theorem nonempty_commutator_mulEquiv
    (h : Function.Surjective fun x : M => (T 1 : ℤ[T;T⁻¹]) • x - x) (x : SplitSpace M) :
    Nonempty (commutator (FundamentalGroup (SplitSpace M) x) ≃* Multiplicative M) := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_nerveClassifyingSpace _ x
  have h1 : (commutator (FundamentalGroup (SplitSpace M) x)).map e.toMonoidHom =
      (rightHom : Multiplicative M ⋊[monomialAut M] Multiplicative ℤ →* Multiplicative ℤ).ker := by
    rw [ker_rightHom_monomialAut M h, commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective e.toMonoidHom e.surjective, commutator_def]
  exact ⟨(e.subgroupMap _).trans ((MulEquiv.subgroupCongr h1).trans (kerEquiv _))⟩

end Space

/-- On a cyclic module in which `T - 1` is invertible it acts surjectively. -/
theorem surjective_T_smul_sub_quotient {I : Ideal ℤ[T;T⁻¹]} {w : ℤ[T;T⁻¹]}
    (hw : (T 1 - 1) * w - 1 ∈ I) :
    Function.Surjective fun x : ℤ[T;T⁻¹] ⧸ I => (T 1 : ℤ[T;T⁻¹]) • x - x := fun x => by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨Ideal.Quotient.mk I (w * a), ?_⟩
  show Ideal.Quotient.mk I (T 1 * (w * a)) - Ideal.Quotient.mk I (w * a) = _
  rw [← map_sub, Ideal.Quotient.eq]
  convert I.mul_mem_right a hw using 1
  ring

/-- The module with three elements on which `T` acts as `-1`. -/
abbrev ThreeModule : Type := ℤ[T;T⁻¹] ⧸ Ideal.span (Set.range ![(3 : ℤ[T;T⁻¹]), T 1 + 1])

/-- It is not zero. -/
instance : Nontrivial ThreeModule := Ideal.Quotient.nontrivial_iff.2 fun h => by
  have hle : Ideal.span (Set.range ![(3 : ℤ[T;T⁻¹]), T 1 + 1]) ≤
      RingHom.ker (eval₂ (Int.castRingHom (ZMod 3)) (-1 : (ZMod 3)ˣ)) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    fin_cases i
    · exact (map_ofNat _ 3).trans (by decide)
    · simp
  have h1 := hle (h ▸ Submodule.mem_top : (1 : ℤ[T;T⁻¹]) ∈ _)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

/-- On it `T - 1` acts surjectively. -/
theorem surjective_T_smul_sub_threeModule :
    Function.Surjective fun x : ThreeModule => (T 1 : ℤ[T;T⁻¹]) • x - x := by
  refine surjective_T_smul_sub_quotient (w := 1) ?_
  have h0 := Ideal.subset_span (α := ℤ[T;T⁻¹]) (Set.mem_range_self (f := ![3, T 1 + 1]) 0)
  have h1 := Ideal.subset_span (α := ℤ[T;T⁻¹]) (Set.mem_range_self (f := ![3, T 1 + 1]) 1)
  convert Ideal.sub_mem _ h1 h0 using 1
  simp
  ring

end Alexander
