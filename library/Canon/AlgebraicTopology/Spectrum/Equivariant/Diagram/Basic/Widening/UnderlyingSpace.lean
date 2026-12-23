import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith

noncomputable section

namespace UnderlyingSpaceWidening

open CategoryTheory OnePoint
open CoordinateFree
open ContAction ContAction.Based
open Topology Filter

/-- The space `ℝ^∞`, realised inside `ℓ²(ℕ)` as the linear span of the coordinate vectors `eₙ`. -/
abbrev realInfty :
    Submodule ℝ (lp (fun (_ : ℕ) => ℝ) 2) :=
  Submodule.span ℝ (Set.range fun k : ℕ => lp.single 2 k (1 : ℝ))

/-- The coordinate vectors `eₙ` form an orthonormal family in `ℓ²(ℕ)`. -/
theorem orthonormal_single :
    Orthonormal ℝ (fun i : ℕ => lp.single 2 i (1 : ℝ)) := by
  rw [orthonormal_iff_ite]
  intro m k
  rw [lp.inner_single_left]
  rw [lp.single_apply]
  rcases eq_or_ne m k with rfl | hne
  · simp
  · simp [hne]

/-- The dimension of `ℝ^∞` is `ℵ₀`, so it is a universe. -/
theorem isUniverse_realInfty : IsUniverse realInfty := by
  have hli := orthonormal_single.linearIndependent
  exact ⟨(rank_span hli).trans ((Cardinal.mk_range_eq _ hli.injective).trans Cardinal.mk_nat)⟩

/-- Given a finite-dimensional subspace `S` of a universe, any finite-dimensional inner-product
space has a linear isometric embedding into the universe with image in `Sᗮ`. -/
theorem exists_isometry_orthogonal
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [IsUniverse E]
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (S : Submodule ℝ E) [FiniteDimensional ℝ S] :
    ∃ j : F →ₗᵢ[ℝ] E, ∀ x, j x ∈ Sᗮ := by
  have hcomplete : CompleteSpace S := FiniteDimensional.complete ℝ S
  -- The complement `Sᗮ` has room for `F`, since the ranks of `S` and `Sᗮ` add up to `ℵ₀`.
  have hroom : (Module.finrank ℝ F : Cardinal) ≤ Module.rank ℝ Sᗮ := by
    have hcompl : IsCompl S Sᗮ := Submodule.isCompl_orthogonal S
    have hrank := Submodule.rank_sup_add_rank_inf_eq S Sᗮ
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, rank_top, rank_bot, add_zero,
      IsUniverse.rank_eq_aleph0 (U := E)] at hrank
    refine not_lt.1 fun hlt => ?_
    have hsmall : Module.rank ℝ S + Module.rank ℝ Sᗮ < Cardinal.aleph0 :=
      Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 ℝ S) (hlt.trans Cardinal.natCast_lt_aleph0)
    exact hsmall.ne hrank.symm
  obtain ⟨t, ht, hind⟩ := le_rank_iff_exists_linearIndependent_finset.1 hroom
  have hdim : Module.finrank ℝ (Submodule.span ℝ (t : Set Sᗮ)) = Module.finrank ℝ F :=
    (finrank_span_finset_eq_card hind).trans ht
  -- Matching orthonormal bases identifies `F` with the span of `t`.
  let φ : F ≃ₗᵢ[ℝ] Submodule.span ℝ (t : Set Sᗮ) := (stdOrthonormalBasis ℝ F).repr.trans
    ((stdOrthonormalBasis ℝ (Submodule.span ℝ (t : Set Sᗮ))).reindex (finCongr hdim)).repr.symm
  exact ⟨Sᗮ.subtypeₗᵢ.comp ((Submodule.span ℝ (t : Set Sᗮ)).subtypeₗᵢ.comp φ.toLinearIsometry),
    fun x => ((φ x : Submodule.span ℝ (t : Set Sᗮ)) : Sᗮ).2⟩

/-- The `G`-universe given by letting the infinite cyclic group act trivially on `ℝ^∞`. -/
def trivialUniverse :
    GUniverse (Multiplicative ℤ) realInfty where
  act := 1
  continuous_act := fun _ => continuous_const
  isUniverse := isUniverse_realInfty
  exists_invariant_le W hW := ⟨W, hW, fun _ _ hw => hw, le_rfl⟩
  exists_fixed :=
    ⟨⟨lp.single 2 0 1,
        Submodule.subset_span (Set.mem_range_self 0)⟩,
      fun h0 => orthonormal_single.ne_zero 0 (congrArg Subtype.val h0), fun _ => rfl⟩
  exists_copy V W hV hW _ := by
    obtain ⟨j, hj⟩ := @exists_isometry_orthogonal _ _ _ isUniverse_realInfty V _ _ hV W hW
    exact ⟨j, fun _ v v' h => show j v' = j v from congrArg j (Subtype.ext h), hj⟩

section Sphere

section Smash

variable {P Q R : Type*}
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]

/-- Extends `f : P × Q → R` to a map `OnePoint P × OnePoint Q → OnePoint R` whose value is `∞`
as soon as one of the two coordinates is `∞`, that is, on the wedge. -/
def smashExt (f : P × Q → R) (z : OnePoint P × OnePoint Q) : OnePoint R :=
  z.1.elim ∞ fun a => z.2.elim ∞ fun b => (f (a, b) : OnePoint R)

/-- Suppose `f` is continuous and the preimage of each closed compact set is contained in a
product of closed compact sets. Then `smashExt f` is continuous. -/
theorem continuous_smashExt {f : P × Q → R} (hf : Continuous f)
    (hprop : ∀ C : Set R, IsClosed C → IsCompact C → ∃ (A : Set P) (B : Set Q),
      IsClosed A ∧ IsCompact A ∧ IsClosed B ∧ IsCompact B ∧ f ⁻¹' C ⊆ A ×ˢ B) :
    Continuous (smashExt f) := by
  rw [continuous_iff_continuousAt]
  -- Continuity at the points of the wedge.
  have hwedge : ∀ (s : OnePoint P) (t : OnePoint Q), (s = ∞ ∨ t = ∞) →
      ContinuousAt (smashExt f) (s, t) := by
    intro s t hst
    have hinfty : smashExt f (s, t) = ∞ := by
      rcases hst with rfl | rfl
      · rfl
      · induction s using OnePoint.rec <;> rfl
    rw [ContinuousAt, hinfty]
    rw [hasBasis_nhds_infty.tendsto_right_iff]
    rintro C ⟨hCcl, hCcpt⟩
    obtain ⟨A, B, hAcl, hAcpt, hBcl, hBcpt, hAB⟩ := hprop C hCcl hCcpt
    have hnhds : ((((↑) '' A : Set (OnePoint P))ᶜ ×ˢ Set.univ) ∪
        (Set.univ ×ˢ ((↑) '' B : Set (OnePoint Q))ᶜ)) ∈ 𝓝 (s, t) := by
      rcases hst with rfl | rfl
      · have hA := (isOpen_compl_image_coe.2 ⟨hAcl, hAcpt⟩).mem_nhds infty_notMem_image_coe
        exact Filter.mem_of_superset (prod_mem_nhds hA Filter.univ_mem) Set.subset_union_left
      · have hB := (isOpen_compl_image_coe.2 ⟨hBcl, hBcpt⟩).mem_nhds infty_notMem_image_coe
        exact Filter.mem_of_superset (prod_mem_nhds Filter.univ_mem hB) Set.subset_union_right
    filter_upwards [hnhds] with ⟨s', t'⟩ hmem
    induction s' using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe x =>
      induction t' using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe y =>
        refine Or.inl ⟨f (x, y), fun hC => ?_, rfl⟩
        obtain ⟨hx, hy⟩ := hAB hC
        rcases hmem with ⟨hout, -⟩ | ⟨-, hout⟩
        · exact hout ⟨x, hx, rfl⟩
        · exact hout ⟨y, hy, rfl⟩
  rintro ⟨s, t⟩
  induction s using OnePoint.rec with
  | infty => exact hwedge _ _ (Or.inl rfl)
  | coe x =>
    induction t using OnePoint.rec with
    | infty => exact hwedge _ _ (Or.inr rfl)
    | coe y =>
      -- Away from the wedge the map is `f` itself.
      have hcomp := continuous_coe.comp hf
      rw [ContinuousAt, nhds_prod_eq]
      rw [nhds_coe_eq, nhds_coe_eq]
      rw [Filter.prod_map_map_eq, Filter.tendsto_map'_iff]
      rw [← nhds_prod_eq]
      exact hcomp.continuousAt

end Smash

variable {H : Type} [Group H] [TopologicalSpace H]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Neither of two orthogonal vectors is longer than their sum. -/
theorem norm_le_of_inner_eq_zero {u w : E} (huw : inner ℝ u w = 0) :
    ‖u‖ ≤ ‖u + w‖ ∧ ‖w‖ ≤ ‖u + w‖ := by
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_real huw
  constructor
  · nlinarith [norm_nonneg (u + w), norm_nonneg u, norm_nonneg w]
  · nlinarith [norm_nonneg (u + w), norm_nonneg u, norm_nonneg w]

/-- For `S ⊆ T`, the map `S × (T - S) → T` that adds the two components. -/
def sumMap (S T : Submodule ℝ E) (hST : S ≤ T) : ↥S × ↥(T ⊓ Sᗮ) → ↥T :=
  fun z => ⟨z.1 + z.2, add_mem (hST z.1.2) z.2.2.1⟩

/-- The addition map `sumMap` is continuous. -/
theorem continuous_sumMap (S T : Submodule ℝ E) (hST : S ≤ T) :
    Continuous (sumMap S T hST) := by
  have hadd : Continuous fun z : ↥S × ↥(T ⊓ Sᗮ) => (z.1 : E) + (z.2 : E) :=
    (continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)
  exact hadd.subtype_mk _

/-- The preimage of a compact set under `sumMap` is contained in a product of two closed balls,
which are compact by finite-dimensionality. -/
theorem sumMap_proper (S T : Submodule ℝ E) [FiniteDimensional ℝ T] (hST : S ≤ T)
    (C : Set ↥T) (_ : IsClosed C) (hC : IsCompact C) :
    ∃ (A : Set ↥S) (B : Set ↥(T ⊓ Sᗮ)), IsClosed A ∧ IsCompact A ∧
      IsClosed B ∧ IsCompact B ∧ sumMap S T hST ⁻¹' C ⊆ A ×ˢ B := by
  have hfinS : FiniteDimensional ℝ ↥S := Submodule.finiteDimensional_of_le hST
  have hfinD : FiniteDimensional ℝ ↥(T ⊓ Sᗮ) := Submodule.finiteDimensional_inf_left T Sᗮ
  obtain ⟨r, hr⟩ := hC.isBounded.subset_closedBall 0
  refine ⟨Metric.closedBall 0 r, Metric.closedBall 0 r,
    Metric.isClosed_closedBall, isCompact_closedBall 0 r,
    Metric.isClosed_closedBall, isCompact_closedBall 0 r, ?_⟩
  rintro ⟨v, w⟩ hvw
  have hsum : ‖(v : E) + w‖ ≤ r := by
    have hball := hr hvw
    rwa [mem_closedBall_zero_iff] at hball
  obtain ⟨hv, hw⟩ :=
    norm_le_of_inner_eq_zero (Submodule.inner_right_of_mem_orthogonal v.2 w.2.2)
  simp only [Submodule.coe_norm, mem_closedBall_zero_iff, Set.mem_prod]
  exact ⟨hv.trans hsum, hw.trans hsum⟩

/-- The structure map `i_{S,T} : S^S ∧ S^{T-S} → S^T` of the sphere prespectrum, which is
`(x, a) ↦ x + a` on finite points. -/
def sphereStructureMap (S T : Submodule ℝ E) [FiniteDimensional ℝ T] (hST : S ≤ T) :
    C(OnePoint ↥S × OnePoint ↥(T ⊓ Sᗮ), OnePoint ↥T) where
  toFun := smashExt (sumMap S T hST)
  continuous_toFun :=
    continuous_smashExt (continuous_sumMap S T hST) (sumMap_proper S T hST)

variable (𝒱 : GUniverse H E)

/-- The homeomorphism of an indexing space `D` of `𝒱` by which `k` acts. -/
def actHomeo (D : 𝒱.indexingSet) (k : H) : ↥D.1 ≃ₜ ↥D.1 where
  toFun v := ⟨𝒱.act k v, D.2.2 k v v.2⟩
  invFun v := ⟨𝒱.act k⁻¹ v, D.2.2 k⁻¹ v v.2⟩
  left_inv v := Subtype.ext <| by
    change (𝒱.act k⁻¹ * 𝒱.act k) v = v
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  right_inv v := Subtype.ext <| by
    change (𝒱.act k * 𝒱.act k⁻¹) v = v
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  continuous_toFun :=
    ((𝒱.act k).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((𝒱.act k⁻¹).continuous.comp continuous_subtype_val).subtype_mk _

/-- The action of `k` on `S^D`: the action on `D`, with `∞` fixed. -/
def sphereAct (D : 𝒱.indexingSet) (k : H) : OnePoint ↥D.1 → OnePoint ↥D.1 :=
  (actHomeo 𝒱 D k).onePointCongr

variable [DiscreteTopology H]

/-- The `G`-prespectrum of spheres over a `G`-universe. Its space at an indexing space `V` is
`S^V`, with the `G`-action inherited from the universe, and its structure maps are
`i_{V,W}(x, a) = x + a`. -/
def sphereGPrespectrum :
    GPrespectrum.{0, 0, 0} 𝒱 where
  space D := OnePoint ↥D.1
  base _ := ∞
  structureMap S T hST :=
    have := T.2.1
    sphereStructureMap S.1 T.1 hST
  structureMap_base _ _ _ _ := rfl
  structureMap_infty _ _ _ z := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe _ => rfl
  structureMap_self D z := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg OnePoint.some (Subtype.ext (add_zero (v : E)))
  structureMap_trans _ _ _ _ _ z c d := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg OnePoint.some (Subtype.ext (add_assoc (v : E) c d))
  act := sphereAct 𝒱
  continuous_act D := continuous_prod_of_discrete_left.2 fun k =>
    (actHomeo 𝒱 D k).onePointCongr.continuous
  act_one D z := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe v =>
      have hone : 𝒱.act 1 v = v := by simp
      exact congrArg OnePoint.some (Subtype.ext hone)
  act_mul D k l z := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe v =>
      have hmul : 𝒱.act (k * l) v = 𝒱.act k (𝒱.act l v) := by
        rw [map_mul]
        rfl
      exact congrArg OnePoint.some (Subtype.ext hmul)
  act_base _ _ := rfl
  structureMap_act _ _ _ k z c d hd := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe v =>
      exact congrArg OnePoint.some (Subtype.ext
        (show 𝒱.act k v + d = 𝒱.act k (v + c) by rw [map_add, hd]))

end Sphere

/-- The prespectrum of spheres `V ↦ S^V` for the infinite cyclic group acting trivially on
`ℝ^∞`. -/
abbrev cyclicSphere :
    GPrespectrum.{0, 0, 0} trivialUniverse :=
  sphereGPrespectrum trivialUniverse

/-- The based `G`-space `SX = ⋁_V S^V` underlying `cyclicSphere`, for `G = Multiplicative ℤ`. -/
def sphereWedge :
    Based (Multiplicative ℤ) :=
  GPrespectrum.underlyingSpace cyclicSphere

/-- The generator preserves each wedge summand of `SX` and acts there as on the sphere:
`g [D, z] = [D, g z]`. -/
theorem sphereWedge_act (D : trivialUniverse.indexingSet) (z : OnePoint ↥D.1) :
    act sphereWedge (Multiplicative.ofAdd 1) (Quot.mk
        (GPrespectrum.WedgeRel cyclicSphere.toPrespectrum) ⟨D, z⟩) =
      Quot.mk (GPrespectrum.WedgeRel
        cyclicSphere.toPrespectrum) ⟨D, cyclicSphere.act D (Multiplicative.ofAdd 1) z⟩ :=
  rfl

/-- On objects, the functor `S : P_G → T_G` for `G = Multiplicative ℤ` takes the sphere
prespectrum `X` to `SX`. -/
theorem underlyingSpaceFunctor_obj : (GPrespectrum.underlyingSpaceFunctor
    (𝒰 := trivialUniverse)).obj cyclicSphere = ⟨sphereWedge⟩ :=
  rfl

/-- `Multiplicative ℤ` is locally compact, which is the hypothesis that
`GPrespectrum.underlyingSpace` places on the group. -/
theorem locallyCompactSpace : LocallyCompactSpace (Multiplicative ℤ) := by
  infer_instance

/-- `Multiplicative ℤ` is not compact. In particular it is no compact Lie group, so it lies
outside the standing assumption of the source. -/
theorem not_compactSpace :
    ¬ CompactSpace (Multiplicative ℤ) := by
  intro hcpt
  have hfin : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  have hinj := (Multiplicative.ofAdd : ℤ ≃ Multiplicative ℤ).injective
  have hinf : Infinite (Multiplicative ℤ) := Infinite.of_injective _ hinj
  exact hinf.not_finite hfin

end UnderlyingSpaceWidening
