import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Opposite
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Reductive
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.SpanDimension
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Regular.TorusCentralizer
import Canon.Lemmas.SatakeTheory.Parabolic.Connected
import Canon.Lemmas.StatementNotions.RegularSlice.RegularConjugate

/-!
# The normaliser of a Borel subgroup

A point of a connected reductive group that normalises the Lie algebra of a Borel subgroup lies in
the Borel subgroup.

Original citation: Borel, Linear Algebraic Groups.
See more: Conrad, Reductive group schemes, Theorem 1.1.9, Remark 1.4.10.

## Main results

* `HopfAlgebra.RootDecomposition.finrank_pointDerivation`: the dimension of the group.
* `HopfAlgebra.RootDecomposition.two_mul_finrank_borelSubalgebra`: the dimension of a Borel
  subalgebra.
* `HopfAlgebra.RootDecomposition.mem_pointsOn_borelIdeal`: a Borel subgroup is its own normaliser.
-/

noncomputable section

open Module RootPairing

universe u v

namespace HopfAlgebra.RootDecomposition

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι : Type v} [Finite ι] {Y : Type u} [AddCommGroup Y]
  {R : RootDatum ι X Y} (F : RootDecomposition φ R)

omit [IsAlgClosed k] in
include F in
/-- The dimension of the group is the number of roots and the dimension of the torus. -/
theorem finrank_pointDerivation [Module.Finite ℤ X] :
    finrank k (PointDerivation k H) = finrank ℤ X + Nat.card ι := by
  rw [← finrank_top, ← F.span_eq_top, ← Set.image_univ, ← Nat.card_univ]
  exact F.finrank_torusRootSpan Set.univ

omit [IsAlgClosed k] in
/-- Twice the dimension of a Borel subalgebra is the number of roots and twice the dimension of the
torus. -/
theorem two_mul_finrank_borelSubalgebra [Module.Finite ℤ X] (b : R.Base) :
    2 * finrank k (F.borelSubalgebra b).toSubmodule = 2 * finrank ℤ X + Nat.card ι := by
  classical
  have hinv : Function.Involutive fun i ↦ R.reflectionPerm i i := reflectionPerm_self_self
  have h2 : Nat.card {i // b.IsPos i} = Nat.card {i // ¬ b.IsPos i} :=
    Nat.card_congr (hinv.toPerm.subtypeEquiv fun i ↦ iff_not_comm.1 (Base.IsPos.neg_iff_not b i))
  have h3 : Nat.card ι = Nat.card {i // b.IsPos i} + Nat.card {i // ¬ b.IsPos i} := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl _)]
  have h4 := F.finrank_torusRootSpan {i | b.IsPos i}
  rw [Set.coe_ofPred] at h4
  rw [borelSubalgebra_toSubmodule]
  omega

variable [ConnectedSpace (PrimeSpectrum H)] [Module.Finite ℤ X] [R.IsReduced]

/-- A point of a Borel subgroup that normalises the opposite one lies in the torus. -/
theorem mem_range_torusPointHom_of_opposite {b c : R.Base} (hc : ∀ i, c.IsPos i ↔ ¬ b.IsPos i)
    {v : WithConv (H →ₐ[k] k)} (hv : ∀ a ∈ F.borelIdeal c, v.ofConv a = 0)
    (hvb : ∀ ξ ∈ F.borelSubalgebra b, PointDerivation.adjoint v.ofConv ξ ∈ F.borelSubalgebra b) :
    v ∈ Set.range (torusPointHom φ) := by
  have := Fintype.ofFinite ι
  refine FurtherTheory.mem_range_torusPointHom_of_adjoint_eq F fun x ↦ ?_
  obtain ⟨l, rfl⟩ := exists_torusVector_eq x
  rw [map_torusVector]
  have h1 : PointDerivation.adjoint v.ofConv (torusLie φ l) - torusLie φ l ∈
      F.heightSpan c 1 := by
    have h := FDComod.act_sub_smul_mem_of_generatedIdeal (M := adjointComodule k H)
      (s := (F.borelSubalgebra c).toSubmodule) (W := (F.borelSubalgebra c).toSubmodule)
      (W' := F.heightSpan c 1) (Submodule.span_le.2 (by
        rintro _ ⟨i, hi, rfl⟩
        exact (F.rootVec_mem_borelSubalgebra_iff c).2 (c.isPos_iff.2 hi)))
      (fun ξ hξ η hη ↦ Set.mem_of_eq_of_mem (lieAction_adjointComodule ξ η)
        (F.lie_mem_heightSpan_one c hξ hη)) v.ofConv.toLinearMap hv
      (F.torusLie_mem_borelSubalgebra c l)
    exact Set.mem_of_eq_of_mem (congrArg₂ (· - ·)
      (convAction_adjointComodule_point v.ofConv (torusLie φ l)).symm
      ((one_smul k _).symm.trans (congrArg (· • torusLie φ l) (map_one v.ofConv).symm))) h
  have h2 : PointDerivation.adjoint v.ofConv (torusLie φ l) - torusLie φ l ∈
      F.borelSubalgebra b :=
    sub_mem (hvb _ (F.torusLie_mem_borelSubalgebra b l)) (F.torusLie_mem_borelSubalgebra b l)
  refine sub_eq_zero.1 ?_
  generalize PointDerivation.adjoint v.ofConv (torusLie φ l) - torusLie φ l = y at h1 h2
  obtain ⟨t, ht, s, hs, rfl⟩ := Submodule.mem_sup.1
    (h2 : y ∈ LinearMap.range (torusLieHom φ) ⊔ F.rootSpan {i | b.IsPos i})
  have hle (S : Set ι) : F.rootSpan S ≤ F.rootSpan Set.univ :=
    Submodule.span_mono (Set.image_mono (Set.subset_univ _))
  have ht0 : t = 0 := Submodule.disjoint_def.1
    (StatementNotions.disjoint_range_torusLieHom_rootSpan F Set.univ) t ht (by
      have h := sub_mem (hle _ h1) (hle _ hs)
      rwa [add_sub_cancel_right] at h)
  rw [ht0, zero_add] at h1 ⊢
  refine Submodule.disjoint_def.1 (F.linearIndependent_rootVec.disjoint_span_image
    (Set.disjoint_left.2 fun i hi hi' ↦ ?_)) s hs h1
  exact (hc i).1 (c.isPos_iff.2 hi') hi

/-- **A Borel subgroup is its own normaliser.** -/
theorem mem_pointsOn_borelIdeal (b : R.Base) {z : (WithConv (H →ₐ[k] k))ˣ}
    (hz : ∀ ξ ∈ F.borelSubalgebra b,
      PointDerivation.adjoint z.val.ofConv ξ ∈ F.borelSubalgebra b) :
    z ∈ pointsOn k (F.borelIdeal b) := by
  obtain ⟨c, hc, -⟩ := b.exists_opposite
  have := (F.isBorel b).prop.1.1
  have := (F.isBorel c).prop.1.1
  have hsum (ξ : PointDerivation k H) : ∃ η ∈ idealLie k (F.borelIdeal b),
      ∃ ζ ∈ idealLie k (F.borelIdeal c), η + ζ = ξ := by
    refine Submodule.mem_sup.1 (?_ : ξ ∈ (idealLie k (F.borelIdeal b)).toSubmodule ⊔
      (idealLie k (F.borelIdeal c)).toSubmodule)
    refine (sup_le ?_ (Submodule.span_le.2 ?_) : LinearMap.range (torusLieHom φ) ⊔
      Submodule.span k (Set.range F.rootVec) ≤ _) (F.span_eq_top.ge Submodule.mem_top)
    · rintro _ ⟨l, rfl⟩
      exact Submodule.mem_sup_left ((F.mem_borelSubalgebra_iff_forall_borelIdeal b).1
        (F.torusLie_mem_borelSubalgebra b l))
    · rintro _ ⟨i, rfl⟩
      by_cases hi : b.IsPos i
      · exact Submodule.mem_sup_left ((F.mem_borelSubalgebra_iff_forall_borelIdeal b).1
          ((F.rootVec_mem_borelSubalgebra_iff b).2 hi))
      · exact Submodule.mem_sup_right ((F.mem_borelSubalgebra_iff_forall_borelIdeal c).1
          ((F.rootVec_mem_borelSubalgebra_iff c).2 ((hc i).2 hi)))
  obtain ⟨p, p', u, u', h⟩ := SatakeTheory.Parabolic.exists_mul_mul_eq (F.borelIdeal b)
    (F.borelIdeal c) hsum z
  have hp (q : Points k (H ⧸ F.borelIdeal b) k) : ∀ ξ ∈ F.borelSubalgebra b,
      lieAdjointRepresentation k H (subgroupPoints _ q).val ξ ∈ F.borelSubalgebra b :=
    fun ξ hξ ↦ adjoint_mem_of_generatedIdeal (s := (F.borelSubalgebra b).toSubmodule)
      (W := (F.borelSubalgebra b).toSubmodule)
      (fun _ h₁ _ h₂ ↦ (F.borelSubalgebra b).lie_mem h₁ h₂) _
      (fun a ha ↦ subgroupPoints_vanish _ q ha) hξ
  obtain ⟨v, hv⟩ : ∃ v : Points k H k, v = subgroupPoints (F.borelIdeal c) (u' * u⁻¹) := ⟨_, rfl⟩
  have hv' : v = subgroupPoints (F.borelIdeal b) p'⁻¹ * z * subgroupPoints (F.borelIdeal b) p := by
    rw [hv, map_mul, map_inv, map_inv, mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, h,
      inv_mul_cancel_left]
  have hvb (ξ : PointDerivation k H) (hξ : ξ ∈ F.borelSubalgebra b) :
      lieAdjointRepresentation k H v.val ξ ∈ F.borelSubalgebra b := by
    rw [hv', Units.val_mul, Units.val_mul, map_mul, map_mul, Module.End.mul_apply,
      Module.End.mul_apply]
    exact hp _ _ (hz _ (hp _ _ hξ))
  obtain ⟨t, ht⟩ := F.mem_range_torusPointHom_of_opposite hc (v := v.val) (fun a ha ↦ by
    rw [hv]
    exact subgroupPoints_vanish _ _ ha) hvb
  have hz' : z = subgroupPoints (F.borelIdeal b) p' * v * subgroupPoints (F.borelIdeal b) p⁻¹ := by
    rw [hv', map_inv, map_inv, mul_assoc _ z, mul_inv_cancel_left, mul_inv_cancel_right]
  have hq (q : Points k (H ⧸ F.borelIdeal b) k) :
      subgroupPoints (F.borelIdeal b) q ∈ pointsOn k (F.borelIdeal b) :=
    Subgroup.subset_closure fun a ha ↦ subgroupPoints_vanish _ q ha
  rw [hz']
  refine mul_mem (mul_mem (hq _) (Subgroup.subset_closure fun a ha ↦ ?_)) (hq _)
  rw [← ht]
  exact (congrArg t.ofConv (F.borelIdeal_le_ker F.minimal_isTorus_ker.prop b ha)).trans
    (map_zero _)

end HopfAlgebra.RootDecomposition
