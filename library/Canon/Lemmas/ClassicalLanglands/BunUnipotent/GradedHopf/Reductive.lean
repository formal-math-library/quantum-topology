import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Indecomposable
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Radical
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Radical
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Basic

/-!
# The unipotent radical of a Borel subgroup of a reductive group

For a connected reductive group the Lie algebra of the unipotent radical is the sum of the lines
of the positive roots. So the functions on the radical are positively graded by the characters,
with one generator for each positive root.

## Main results

* `HopfAlgebra.BorelTorus.exists_isPositiveGrading_radical`: the grading and its multiplicities.
* `HopfAlgebra.BorelTorus.sum_degree_eq_finsum_positiveRoots`: sums over the generators.
-/

noncomputable section

universe u v

namespace HopfAlgebra.BorelTorus

open PositiveGradedBialgebra

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [DecidableEq X] (P : BorelTorus k H X)
  [P.radical.IsHopfIdeal k]

/-- A tangent vector of the radical, as one of the group. -/
def radicalTangent : PointDerivation k (H ⧸ P.radical) →ₗ[k] PointDerivation k H :=
  (PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k) P.radical)).toLinearMap

omit [CharZero k] [DecidableEq X] in
theorem toForm_radicalTangent (ξ : PointDerivation k (H ⧸ P.radical)) (a : H) :
    PointDerivation.toForm k H (P.radicalTangent ξ) a =
      PointDerivation.toForm k (H ⧸ P.radical) ξ (Ideal.Quotient.mk P.radical a) :=
  rfl

omit [CharZero k] [DecidableEq X] in
/-- The tangent vectors of the radical inject into those of the group. -/
theorem radicalTangent_injective : Function.Injective P.radicalTangent := fun ξ η h =>
  PointDerivation.ext fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    simpa only [toForm_radicalTangent] using congrArg (fun z => PointDerivation.toForm k H z a) h

omit [CharZero k] [DecidableEq X] in
/-- The tangent vectors of the radical are those of the group that kill its ideal. -/
theorem mem_range_radicalTangent {η : PointDerivation k H} :
    η ∈ LinearMap.range P.radicalTangent ↔
      ∀ a ∈ P.radical, PointDerivation.toForm k H η a = 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨ξ, rfl⟩ a ha
    rw [toForm_radicalTangent, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · refine ⟨PointDerivation.mk ((P.radical.restrictScalars k).liftQ
      (PointDerivation.toForm k H η) fun a ha => h a ha) fun a b => ?_, PointDerivation.ext fun _ => rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact PointDerivation.toForm_mul η a b

/-- The derivations of degree `x` are the tangent vectors of weight `x`. -/
theorem mem_degreeDerivations_radical_iff (x : X) (ξ : PointDerivation k (H ⧸ P.radical)) :
    ξ ∈ degreeDerivations (CharacterAction.conjugation P.isNormalised_radical).grading x ↔
      P.radicalTangent ξ ∈ P.weightSpace x := by
  rw [CharacterAction.mem_degreeDerivations_conjugation_iff _ character_separating,
    P.mem_weightSpace]
  exact forall_congr' fun s => ⟨fun h => PointDerivation.ext h,
    fun h a => congrArg (fun z => PointDerivation.toForm k H z a) h⟩

/-- The derivations of degree `x`, as tangent vectors of the group. -/
theorem map_radicalTangent_degreeDerivations (x : X) :
    (degreeDerivations (CharacterAction.conjugation P.isNormalised_radical).grading x).map
      P.radicalTangent = LinearMap.range P.radicalTangent ⊓ P.weightSpace x := by
  ext η
  simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_range,
    mem_degreeDerivations_radical_iff]
  exact ⟨fun ⟨ξ, hξ, e⟩ => ⟨⟨ξ, e⟩, e ▸ hξ⟩, fun ⟨⟨ξ, e⟩, hη⟩ => ⟨ξ, e ▸ hη, e⟩⟩

variable [Algebra.FiniteType k H]

section Decomposition

variable {ι : Type v} [Finite ι] {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y}
  (F : RootDecomposition P.torus R) {b : R.Base} (hb : P.borel = F.borelIdeal b)
include hb

omit [DecidableEq X] in
/-- The tangent vectors of the radical are the combinations of positive root vectors. -/
theorem range_radicalTangent :
    LinearMap.range P.radicalTangent = F.rootSpan {i | b.IsPos i} := by
  have hI : P.radical = F.radicalIdeal b :=
    P.isUnipotentRadical.unique (by rw [hb]; exact F.isUnipotentRadical b)
  ext η
  rw [mem_range_radicalTangent, F.mem_rootSpan_iff_forall_radicalIdeal b, hI]

omit [DecidableEq X] [P.radical.IsHopfIdeal k] hb in
/-- The vectors of weight `x` among the combinations of positive root vectors. -/
theorem rootSpan_inf_weightSpace (x : X) {η : PointDerivation k H}
    (hη : η ∈ F.rootSpan {i | b.IsPos i} ⊓ P.weightSpace x) (hη0 : η ≠ 0) :
    ∃ i, b.IsPos i ∧ R.root i = x ∧ η ∈ Submodule.span k {F.rootVec i} := by
  obtain ⟨hη, hx⟩ := hη
  rcases F.eigen_cases hη0 (P.mem_weightSpace_iff_forall_lie.1 hx) with ⟨rfl, -⟩ | ⟨i, hi, hmem⟩
  · refine absurd ((FDComod.iSupIndep_weightSpace P.torus (adjointComodule k H) 0).le_bot (x := η)
      ⟨mem_weightSpace_adjointComodule_iff.2 (P.mem_weightSpace_iff_forall_lie.1 hx), ?_⟩) hη0
    refine (Submodule.span_le.mpr ?_) hη
    rintro _ ⟨i, -, rfl⟩
    exact Submodule.mem_iSup_of_mem (R.root i) (Submodule.mem_iSup_of_mem (R.ne_zero i)
      (mem_weightSpace_adjointComodule_iff.2 fun l => F.lie_torus l i))
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hmem
    have hc : c ≠ 0 := fun h => hη0 (by rw [h, zero_smul])
    refine ⟨i, (F.rootVec_mem_borelSubalgebra_iff b).1 ?_, hi, hmem⟩
    exact (Submodule.smul_mem_iff _ hc).1 (Submodule.mem_sup_right hη)

/-- A character that is no positive root has no derivations. -/
theorem degreeDerivations_eq_bot {x : X} (hx : ∀ i, b.IsPos i → R.root i ≠ x) :
    degreeDerivations (CharacterAction.conjugation P.isNormalised_radical).grading x = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun ξ hξ => P.radicalTangent_injective ?_
  rw [map_zero]
  by_contra h0
  have h := Submodule.mem_map_of_mem (f := P.radicalTangent) hξ
  rw [map_radicalTangent_degreeDerivations, P.range_radicalTangent F hb] at h
  obtain ⟨i, hi, hix, -⟩ := P.rootSpan_inf_weightSpace F x h h0
  exact hx i hi hix

/-- A positive root has one line of derivations. -/
theorem finrank_degreeDerivations_root {i : ι} (hi : b.IsPos i) :
    Module.finrank k (degreeDerivations
      (CharacterAction.conjugation P.isNormalised_radical).grading (R.root i)) = 1 := by
  have h : (degreeDerivations (CharacterAction.conjugation P.isNormalised_radical).grading
      (R.root i)).map P.radicalTangent = Submodule.span k {F.rootVec i} := by
    rw [map_radicalTangent_degreeDerivations, P.range_radicalTangent F hb]
    refine le_antisymm (fun η hη => ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr
      ⟨F.rootVec_mem_rootSpan hi, P.mem_weightSpace_iff_forall_lie.2 fun l => F.lie_torus l i⟩)
    by_cases h0 : η = 0
    · rw [h0]; exact zero_mem _
    obtain ⟨j, -, hj, hmem⟩ := P.rootSpan_inf_weightSpace F _ hη h0
    rwa [R.root.injective hj] at hmem
  rw [(Submodule.equivMapOfInjective _ P.radicalTangent_injective _).finrank_eq, h,
    finrank_span_singleton (F.rootVec_ne_zero i)]

end Decomposition

/-- **The functions on the unipotent radical of a Borel subgroup of a connected reductive group
are positively graded, with one generator for each positive root.** -/
theorem exists_isPositiveGrading_radical [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) : ∃ deg : X →+ ℤ,
      IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading ∧
      (∀ x ∈ P.positiveRoots, 0 < deg x) ∧
      (∀ x ∈ P.positiveRoots, Module.finrank k (degreeDerivations
        (CharacterAction.conjugation P.isNormalised_radical).grading x) = 1) ∧
      (∀ x ∉ P.positiveRoots,
        degreeDerivations (CharacterAction.conjugation P.isNormalised_radical).grading x = ⊥) := by
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq
  have hroots : P.positiveRoots = R.root '' {i | b.IsPos i} := F.positiveRoots_eq hb
  refine ⟨(R.toLinearMap.flip (∑ᶠ (i) (_ : b.IsPos i), R.coroot i)).toAddMonoidHom,
    P.isPositiveGrading_radical fun x hx => P.degreeDerivations_eq_bot F hb fun i hi e => ?_,
    ?_, ?_, ?_⟩
  · subst e
    have := b.toLinearMap_root_sum_posCoroot i
    have hpos : 0 < b.height i := hi
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.flip_apply] at hx
    omega
  · rw [hroots]
    rintro _ ⟨i, hi, rfl⟩
    have := b.toLinearMap_root_sum_posCoroot i
    have hpos : 0 < b.height i := hi
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.flip_apply]
    omega
  · rw [hroots]
    rintro _ ⟨i, hi, rfl⟩
    exact P.finrank_degreeDerivations_root F hb hi
  · rw [hroots]
    exact fun x hx => P.degreeDerivations_eq_bot F hb fun i hi e => hx ⟨i, hi, e⟩

/-- A sum over the generators of the functions on the radical is a sum over the positive roots. -/
theorem sum_degree_eq_finsum_positiveRoots [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) {deg : X →+ ℤ}
    (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
    {I : Type v} [Fintype I]
    (G : Generators (k := k) (CharacterAction.conjugation P.isNormalised_radical).grading I)
    {M : Type*} [AddCommMonoid M] (f : X → M) :
    ∑ i, f (G.degree i) = ∑ᶠ α ∈ P.positiveRoots, f α := by
  obtain ⟨-, -, -, h1, h0⟩ := P.exists_isPositiveGrading_radical hH
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  have hfin : P.positiveRoots.Finite :=
    (Set.finite_range R.root).subset (F.range_root ▸ P.positiveRoots_subset)
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  exact G.sum_degree_eq hA hfin.toFinset (fun x hx => h1 x (hfin.mem_toFinset.mp hx))
    (fun x hx => h0 x (mt hfin.mem_toFinset.mpr hx)) f

end HopfAlgebra.BorelTorus
