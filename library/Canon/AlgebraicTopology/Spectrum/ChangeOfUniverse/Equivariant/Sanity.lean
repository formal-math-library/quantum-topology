import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse.Equivariant
import Canon.AlgebraicTopology.Spectrum.Spectrification
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Topology.Algebra.Constructions

universe w u u' v

noncomputable section

namespace CoordinateFree.EquivariantSanity

open CategoryTheory
open OnePoint Topology

variable {G : Type w} [Group G]
variable [TopologicalSpace G] {U : Type u}
variable [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {U' : Type u'}
variable [NormedAddCommGroup U'] [InnerProductSpace ℝ U']

/-- A model of `ℝ^∞`: the linear span in `ℓ²(ℕ)` of the standard basis vectors `eₙ`. -/
abbrev realInfty :
    Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ
    (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))

theorem orthonormal_single :
    Orthonormal ℝ (fun k : ℕ => lp.single 2 k (1 : ℝ)) := by
  refine orthonormal_iff_ite.2 fun k l => ?_
  rw [lp.inner_single_left]
  rw [lp.single_apply]
  by_cases hkl : k = l
  · subst hkl
    simp
  · simp [hkl]

theorem isUniverse_realInfty :
    IsUniverse realInfty := by
  have hind := orthonormal_single.linearIndependent
  refine ⟨(rank_span hind).trans ?_⟩
  exact (Cardinal.mk_range_eq _ hind.injective).trans Cardinal.mk_nat

/-- Inside a universe, every finite-dimensional inner-product space embeds isometrically and
linearly so as to be orthogonal to a prescribed finite-dimensional subspace `W`. -/
theorem exists_isometry_orthogonal [IsUniverse U]
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (W : Submodule ℝ U) [FiniteDimensional ℝ W] :
    ∃ j : V →ₗᵢ[ℝ] U, ∀ x, j x ∈ Wᗮ := by
  have hWcomplete : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hsplit : IsCompl W Wᗮ := Submodule.isCompl_orthogonal W
  -- `W` and its complement have ranks with sum `ℵ₀`
  have hrank := Submodule.rank_sup_add_rank_inf_eq W Wᗮ
  rw [hsplit.sup_eq_top, hsplit.inf_eq_bot, rank_top, rank_bot, add_zero,
    IsUniverse.rank_eq_aleph0 (U := U)] at hrank
  -- hence `V` fits into the complement
  have hfits : (Module.finrank ℝ V : Cardinal) ≤ Module.rank ℝ Wᗮ := by
    refine not_lt.1 fun hsmall => ?_
    have hfin := hsmall.trans Cardinal.natCast_lt_aleph0
    exact (Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 ℝ W) hfin).ne hrank.symm
  obtain ⟨s, hcard, hind⟩ := le_rank_iff_exists_linearIndependent_finset.1 hfits
  have hdim : Module.finrank ℝ (Submodule.span ℝ (s : Set Wᗮ)) = Module.finrank ℝ V :=
    (finrank_span_finset_eq_card hind).trans hcard
  let ψ : V ≃ₗᵢ[ℝ] Submodule.span ℝ (s : Set Wᗮ) := (stdOrthonormalBasis ℝ V).repr.trans
    ((stdOrthonormalBasis ℝ (Submodule.span ℝ (s : Set Wᗮ))).reindex (finCongr hdim)).repr.symm
  refine ⟨Wᗮ.subtypeₗᵢ.comp ((Submodule.span ℝ (s : Set Wᗮ)).subtypeₗᵢ.comp
    ψ.toLinearIsometry), fun x => ?_⟩
  exact ((ψ x : Submodule.span ℝ (s : Set Wᗮ)) : Wᗮ).2

/-- The space `ℝ^∞` as a `G`-universe, all elements of `G` acting as the identity. -/
def trivialUniverse (G : Type w) [Group G] [TopologicalSpace G] :
    GUniverse G realInfty :=
  { act := 1, continuous_act := fun _ => continuous_const, isUniverse := isUniverse_realInfty,
    exists_invariant_le := fun S hS => ⟨S, hS, fun _ _ hx => hx, le_rfl⟩,
    exists_fixed :=
      ⟨⟨lp.single 2 0 1,
          Submodule.subset_span (Set.mem_range_self 0)⟩,
        fun hz => orthonormal_single.ne_zero 0 (congrArg Subtype.val hz), fun _ => rfl⟩,
    exists_copy := fun A B hA hB _ =>
      let ⟨j, hj⟩ := @exists_isometry_orthogonal _ _ _ isUniverse_realInfty A _ _ hA B hB
      ⟨j, fun _ x y hxy => show j y = j x from congrArg j (Subtype.ext hxy), hj⟩ }

/-- The sign representation: `ℤˣ` acts on the line `ℝ`, with `-1` acting by negation. -/
def signRep :
    ℤˣ →* (ℝ ≃ₗᵢ[ℝ] ℝ) :=
  { toFun := fun a => if (a : ℤ) = 1 then 1 else LinearIsometryEquiv.neg ℝ,
    map_one' := if_pos rfl, map_mul' := fun a b => by
      rcases Int.units_eq_one_or a with rfl | rfl <;>
        rcases Int.units_eq_one_or b with rfl | rfl <;> ext t <;>
          simp [LinearIsometryEquiv.coe_mul] }

/-- For every group `G`, the trivial action turns `ℝ^∞` into a `G`-universe.
Catalogue: ht-def-g-universe. -/
theorem nonempty_gUniverse_realInfty :
    Nonempty (GUniverse G realInfty) :=
  ⟨trivialUniverse G⟩

/-- In any `G`-universe one finds two nonzero fixed vectors orthogonal to one another.
Catalogue: ht-def-g-universe. -/
theorem exists_orthogonal_fixed (𝒰 : GUniverse G U) :
    ∃ a b : U, a ≠ 0 ∧ b ≠ 0 ∧ (∀ k, 𝒰.act k a = a) ∧
      (∀ k, 𝒰.act k b = b) ∧ inner ℝ a b = 0 := by
  obtain ⟨a, ha, hfixed⟩ := 𝒰.exists_fixed
  have hline : a ∈ (ℝ ∙ a) := Submodule.mem_span_singleton_self a
  have hstable : ∀ k, ∀ x ∈ (ℝ ∙ a), 𝒰.act k x ∈ (ℝ ∙ a) := by
    intro k x hx
    rcases Submodule.mem_span_singleton.1 hx with ⟨r, rfl⟩
    rw [map_smul, hfixed]
    exact Submodule.smul_mem _ _ hline
  -- copy the fixed line into its own orthogonal complement
  obtain ⟨j, hj, hperp⟩ := 𝒰.exists_copy (ℝ ∙ a) (ℝ ∙ a) inferInstance inferInstance hstable
  have hne : j ⟨a, hline⟩ ≠ 0 := by
    intro hz
    have hnorm := j.norm_map ⟨a, hline⟩
    rw [hz, norm_zero] at hnorm
    exact ha (congrArg Subtype.val (norm_eq_zero.1 hnorm.symm))
  exact ⟨a, j ⟨a, hline⟩, ha, hne, hfixed,
    fun k => (hj k ⟨a, hline⟩ ⟨a, hline⟩ (hfixed k).symm).symm,
    Submodule.inner_right_of_mem_orthogonal hline (hperp ⟨a, hline⟩)⟩

/-- Isotropy groups are closed, because the action is continuous: given a vector `u` of a
`G`-universe, the set of elements of `G` that fix `u` is closed in `G`.
Catalogue: ht-def-g-universe. -/
theorem isClosed_stabilizer (𝒰 : GUniverse G U) (u : U) :
    IsClosed {k : G | 𝒰.act k u = u} :=
  isClosed_eq (𝒰.continuous_act u)
    continuous_const

omit [TopologicalSpace G] in
/-- If `G` is indiscrete, then each of its universes is trivial: an orbit map `k ↦ k a` is
continuous from an indiscrete space to a Hausdorff one, hence constant. So the continuity
condition on the action genuinely excludes some actions.
Catalogue: ht-def-g-universe. -/
theorem isTrivial_of_indiscrete
    (𝒰 : @GUniverse G _ ⊤ U _ _) : @GUniverse.IsTrivial G _ ⊤ U _ _ 𝒰 := by
  intro g a
  let _i : TopologicalSpace G := ⊤
  -- the elements that move `a` form an open set, and only two sets are open
  have hmoved : IsOpen ((fun k => 𝒰.act k a) ⁻¹' {a}ᶜ) :=
    (isClosed_singleton.isOpen_compl).preimage (𝒰.continuous_act a)
  by_contra hga
  obtain hnone | hall := (TopologicalSpace.isOpen_top_iff _).1 hmoved
  · exact Set.eq_empty_iff_forall_notMem.1 hnone g hga
  · have hone : (1 : G) ∈ (fun k => 𝒰.act k a) ⁻¹' {a}ᶜ := by
      rw [hall]; exact Set.mem_univ _
    refine hone ?_
    simp

/-- With its trivial action, `ℝ^∞` is a `G`-trivial universe.
Catalogue: ht-def-trivial-g-universe. -/
theorem isTrivial_trivialUniverse :
    (trivialUniverse G).IsTrivial :=
  fun _ _ => by rfl

/-- Every universe over the one-element group is `G`-trivial.
Catalogue: ht-def-trivial-g-universe. -/
theorem isTrivial_of_unit (𝒰 : GUniverse Unit U) :
    𝒰.IsTrivial := by
  intro k x
  rw [Subsingleton.elim k 1, map_one]; rfl

/-- No `ℤˣ`-trivial universe is complete, since the sign representation does not embed in it.
Catalogue: ht-def-trivial-g-universe, ht-def-g-universe. -/
theorem not_isComplete_of_isTrivial {𝒰 : GUniverse ℤˣ U}
    (h : 𝒰.IsTrivial) : ¬ 𝒰.IsComplete := by
  intro hall
  obtain ⟨j, hj⟩ := hall ℝ signRep fun _ => continuous_of_discreteTopology
  have hmove := hj (-1) 1
  rw [h (-1) (j 1)] at hmove
  have hone := j.injective hmove
  norm_num [signRep] at hone

/-- The case of `ℝ^∞`: with trivial action it is not a complete `ℤˣ`-universe.
Catalogue: ht-def-g-universe. -/
theorem not_isComplete_trivialUniverse :
    ¬ (trivialUniverse ℤˣ).IsComplete := fun hcomplete =>
  not_isComplete_of_isTrivial isTrivial_trivialUniverse hcomplete

/-- Every universe over the one-element group is complete.
Catalogue: ht-def-g-universe. -/
theorem isComplete_of_unit (𝒰 : GUniverse Unit U) :
    𝒰.IsComplete := by
  intro E _ _ _ σ _
  have huniverse := 𝒰.isUniverse
  obtain ⟨j, _⟩ := exists_isometry_orthogonal E (⊥ : Submodule ℝ U)
  refine ⟨j, fun k x => ?_⟩
  rw [Subsingleton.elim k 1, map_one, map_one]; rfl

section Irreducible

variable {V : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The restriction of an orthogonal representation `ρ` of `G` on `V` to an invariant subspace
`W`, as an orthogonal representation of `G` on `W`. -/
def restrictRep (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (W : Submodule ℝ V)
    (hW : ∀ k, ∀ x ∈ W, ρ k x ∈ W) : G →* (W ≃ₗᵢ[ℝ] W) where
  toFun k :=
    ⟨{  toFun := fun y => ⟨ρ k y, hW k y y.2⟩
        invFun := fun y => ⟨ρ k⁻¹ y, hW k⁻¹ y y.2⟩
        left_inv := fun y => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp)
        map_add' := fun y z => Subtype.ext (by simp)
        map_smul' := fun c y => Subtype.ext (by simp) },
      fun y => by simp [Submodule.coe_norm]⟩
  map_one' := by ext y; simp
  map_mul' k l := by ext y; simp

omit [TopologicalSpace G] in
@[simp] theorem coe_restrictRep (ρ : G →* (V ≃ₗᵢ[ℝ] V))
    (W : Submodule ℝ V) (hW : ∀ k, ∀ x ∈ W, ρ k x ∈ W) (g : G) (w : W) :
    (restrictRep ρ W hW g w : V) = ρ g w := by rfl

/-- An orthogonal representation `ρ` of `G` on `V` is *irreducible* if `V` is nonzero and its
only invariant subspaces are `0` and `V`. -/
def IsIrreducibleRep
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) : Prop :=
  Nontrivial V ∧
    ∀ S : Submodule ℝ V, (∀ k, ∀ x ∈ S, ρ k x ∈ S) → S = ⊥ ∨ S = ⊤

/-- The linear representation underlying an orthogonal one. -/
def linearRep (ρ : G →* (V ≃ₗᵢ[ℝ] V)) :
    Representation ℝ G V where
  toFun k := (ρ k).toLinearEquiv.toLinearMap
  map_one' := by ext y; simp
  map_mul' k l := by ext y; simp

omit [TopologicalSpace G] in
/-- `IsIrreducibleRep` agrees with Mathlib's notion: it holds for `ρ` if and only if the
subrepresentations of the underlying linear representation form a simple order. -/
theorem isIrreducibleRep_iff
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) : IsIrreducibleRep ρ ↔
      (linearRep ρ).IsIrreducible := by
  refine ⟨?_, fun hsimple => ?_⟩
  · rintro ⟨hnontriv, hdich⟩
    refine { exists_pair_ne := ?_, eq_bot_or_eq_top := fun A => ?_ }
    · obtain ⟨y, hy⟩ := exists_ne (0 : V)
      refine ⟨⊥, ⊤, fun hbt => hy ?_⟩
      have htop : y ∈ (⊤ : Subrepresentation (linearRep ρ)).toSubmodule := Submodule.mem_top
      rw [← hbt] at htop
      exact (Submodule.mem_bot ℝ).1 htop
    · exact (hdich A.toSubmodule (fun k y hy => A.apply_mem_toSubmodule k hy)).imp
        (fun h => Subrepresentation.toSubmodule_injective h)
        (fun h => Subrepresentation.toSubmodule_injective h)
  · refine ⟨?_, fun S hS => ?_⟩
    · by_contra htriv
      have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.1 htriv
      obtain ⟨A, B, hne⟩ := hsimple.exists_pair_ne
      exact hne (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
    · exact (hsimple.eq_bot_or_eq_top ⟨S, fun k y hy => hS k y hy⟩).imp
        (fun h => congrArg Subrepresentation.toSubmodule h)
        (fun h => congrArg Subrepresentation.toSubmodule h)

omit [TopologicalSpace G] in
/-- The orthogonal complement of an invariant subspace is invariant. -/
theorem orthogonal_invariant (ρ : G →* (V ≃ₗᵢ[ℝ] V))
    (W : Submodule ℝ V) (hW : ∀ k, ∀ x ∈ W, ρ k x ∈ W) :
    ∀ k, ∀ x ∈ Wᗮ, ρ k x ∈ Wᗮ := by
  intro k y hy
  refine (Submodule.mem_orthogonal W _).2 fun z hz => ?_
  have hback : z = ρ k (ρ k⁻¹ z) := by simp
  rw [hback]
  rw [LinearIsometryEquiv.inner_map_map]
  exact Submodule.inner_right_of_mem_orthogonal (hW k⁻¹ z hz) hy

omit [TopologicalSpace G] in
/-- The orthogonal projection to an invariant subspace commutes with the action. -/
theorem starProjection_map [FiniteDimensional ℝ V]
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (W : Submodule ℝ V)
    (hW : ∀ k, ∀ x ∈ W, ρ k x ∈ W) (g : G) (v : V) :
    W.starProjection (ρ g v) =
      ρ g (W.starProjection v) := by
  have hin : ρ g (W.starProjection v) ∈ W := hW g _ (W.starProjection_apply_mem v)
  have hperp := orthogonal_invariant ρ W hW g _
    (W.sub_starProjection_mem_orthogonal v)
  rw [map_sub] at hperp
  exact Submodule.eq_starProjection_of_mem_orthogonal hin hperp

/-- If an invariant subspace `S` and its orthogonal complement both have equivariant isometric
embeddings in a `G`-universe, the entire representation has one too. The two images may fail to be
orthogonal; to repair this, `S` is moved to a copy orthogonal to the image of `Sᗮ`, which exists
because a universe has room for further copies of its finite-dimensional subrepresentations. -/
theorem exists_equivariant_of_orthogonal
    (𝒱 : GUniverse G U) [FiniteDimensional ℝ V]
    (σ : G →* (V ≃ₗᵢ[ℝ] V))
    (S : Submodule ℝ V) (hS : ∀ k, ∀ x ∈ S, σ k x ∈ S)
    (i : S →ₗᵢ[ℝ] U)
    (hi : ∀ k x, i (restrictRep σ S hS k x) = 𝒱.act k (i x))
    (j : Sᗮ →ₗᵢ[ℝ] U)
    (hj : ∀ k x, j (restrictRep σ Sᗮ (orthogonal_invariant σ S hS) k x) = 𝒱.act k (j x)) :
    ∃ e : V →ₗᵢ[ℝ] U, ∀ k x, e (σ k x) = 𝒱.act k (e x) := by
  -- replace `i` by an embedding whose image is orthogonal to that of `j`
  obtain ⟨i', hi', hperp⟩ : ∃ i' : S →ₗᵢ[ℝ] U,
      (∀ k x, i' (restrictRep σ S hS k x) = 𝒱.act k (i' x)) ∧
        ∀ x y, inner ℝ (i' x) (j y) = 0 := by
    have hstable : ∀ k, ∀ a ∈ LinearMap.range i.toLinearMap,
        𝒱.act k a ∈ LinearMap.range i.toLinearMap := by
      rintro k _ ⟨x, rfl⟩
      exact ⟨restrictRep σ S hS k x, hi k x⟩
    obtain ⟨c, hc, hcperp⟩ := 𝒱.exists_copy
      (LinearMap.range i.toLinearMap) (LinearMap.range j.toLinearMap)
      inferInstance inferInstance hstable
    let r : S →ₗᵢ[ℝ] LinearMap.range i.toLinearMap :=
      ⟨i.toLinearMap.rangeRestrict, fun x => i.norm_map x⟩
    refine ⟨c.comp r, fun k x => ?_, fun x y => ?_⟩
    · exact hc k (r x) (r (restrictRep σ S hS k x)) (hi k x)
    · exact Submodule.inner_left_of_mem_orthogonal
        (LinearMap.mem_range_self j.toLinearMap y) (hcperp (r x))
  let F : V →ₗ[ℝ] U :=
    i'.toLinearMap ∘ₗ (S.orthogonalProjectionOnto : V →ₗ[ℝ] S) +
      j.toLinearMap ∘ₗ (Sᗮ.orthogonalProjectionOnto : V →ₗ[ℝ] Sᗮ)
  have hnorm : ∀ x, ‖F x‖ = ‖x‖ := by
    intro x
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (hperp (S.orthogonalProjectionOnto x) (Sᗮ.orthogonalProjectionOnto x))
    rw [i'.norm_map, j.norm_map] at hpyth
    have hdecomp := Submodule.norm_sq_eq_add_norm_sq_projection x S
    refine (sq_eq_sq₀ (norm_nonneg (F x)) (norm_nonneg x)).1 ?_
    change ‖i' (S.orthogonalProjectionOnto x) + j (Sᗮ.orthogonalProjectionOnto x)‖ ^ 2 = ‖x‖ ^ 2
    linarith
  refine ⟨⟨F, hnorm⟩, fun k x => ?_⟩
  have hfst : S.orthogonalProjectionOnto (σ k x) =
      restrictRep σ S hS k (S.orthogonalProjectionOnto x) :=
    Subtype.ext (starProjection_map σ S hS k x)
  have hsnd : Sᗮ.orthogonalProjectionOnto (σ k x) =
      restrictRep σ Sᗮ (orthogonal_invariant σ S hS) k (Sᗮ.orthogonalProjectionOnto x) :=
    Subtype.ext (starProjection_map σ Sᗮ (orthogonal_invariant σ S hS) k x)
  change i' (S.orthogonalProjectionOnto (σ k x)) + j (Sᗮ.orthogonalProjectionOnto (σ k x)) =
    𝒱.act k (i' (S.orthogonalProjectionOnto x) + j (Sᗮ.orthogonalProjectionOnto x))
  rw [map_add, hfst, hsnd, hi', hj]

/-- **Completeness can be tested on irreducibles.** A `G`-universe is complete as soon as every
*irreducible* finite-dimensional orthogonal representation of `G` has an equivariant linear isometry
into it. The reason is that any other nonzero representation splits as `S ⊕ Sᗮ` with both summands
invariant and of smaller dimension, and orthogonal copies of these fit into the universe. So the
condition `IsComplete`, on all finite-dimensional representations, is no stronger than its
restriction to irreducible ones.
Catalogue: ht-def-g-universe. -/
theorem isComplete_iff_irreducible
    (𝒱 : GUniverse G U) : 𝒱.IsComplete ↔
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        (σ : G →* (E ≃ₗᵢ[ℝ] E)), (∀ x, Continuous fun k => σ k x) → IsIrreducibleRep σ →
        ∃ j : E →ₗᵢ[ℝ] U, ∀ k x, j (σ k x) = 𝒱.act k (j x) := by
  constructor
  · intro hcomplete E _ _ _ σ hσ _
    exact hcomplete E σ hσ
  intro hirr
  -- it is enough to treat the representations of dimension below a given bound
  suffices hall : ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (σ : G →* (E ≃ₗᵢ[ℝ] E)), Module.finrank ℝ E < n →
      (∀ x, Continuous fun k => σ k x) →
      ∃ j : E →ₗᵢ[ℝ] U, ∀ k x, j (σ k x) = 𝒱.act k (j x) by
    intro E _ _ _ σ hσ
    exact hall _ E σ (Nat.lt_succ_self (Module.finrank ℝ E)) hσ
  intro n
  induction n with
  | zero =>
    intro E _ _ _ σ hE _
    exact (Nat.not_lt_zero _ hE).elim
  | succ n hn =>
    intro E _ _ _ σ hE hσ
    rcases subsingleton_or_nontrivial E with hzero | hnontriv
    · have := 𝒱.isUniverse
      obtain ⟨j, _⟩ := exists_isometry_orthogonal E (⊥ : Submodule ℝ U)
      refine ⟨j, fun k x => ?_⟩
      obtain rfl : x = 0 := Subsingleton.elim x 0
      simp
    by_cases hσirr : IsIrreducibleRep σ
    · exact hirr E σ hσ hσirr
    have hproper : ∃ S : Submodule ℝ E,
        (∀ k, ∀ x ∈ S, σ k x ∈ S) ∧ S ≠ ⊥ ∧ S ≠ ⊤ := by
      by_contra hnone
      refine hσirr ⟨hnontriv, fun S hS => ?_⟩
      by_contra hS'
      exact hnone ⟨S, hS, not_or.1 hS'⟩
    obtain ⟨S, hS, hSbot, hStop⟩ := hproper
    have hperp : Sᗮ ≠ ⊤ := mt (Submodule.orthogonal_eq_top_iff S).1 hSbot
    have hbound := Nat.le_of_lt_succ hE
    obtain ⟨i, hi⟩ := hn S (restrictRep σ S hS)
      ((Submodule.finrank_lt hStop).trans_le hbound)
      (fun x => (hσ x).subtype_mk _)
    obtain ⟨j, hj⟩ := hn Sᗮ (restrictRep σ Sᗮ (orthogonal_invariant σ S hS))
      ((Submodule.finrank_lt hperp).trans_le hbound)
      (fun x => (hσ x).subtype_mk _)
    exact exists_equivariant_of_orthogonal 𝒱 σ S hS i hi j hj

omit [TopologicalSpace G] in
/-- **Schur's lemma for inner products.** An injective equivariant linear map `ψ` between orthogonal
representations is a positive multiple of an isometry whenever its source `V` is irreducible. To see
this, write the invariant inner product `⟪ψ x, ψ y⟫` on `V` as `⟪T x, y⟫` with `T` symmetric. Some
eigenspace of `T` is nonzero, and it is invariant, so it is all of `V`. Hence a subrepresentation
isomorphic to `V` is also isometric to it, up to rescaling the isomorphism. -/
theorem exists_isometry_of_injective
    [FiniteDimensional ℝ V]
    (τ : G →* (U ≃ₗᵢ[ℝ] U)) (σ : G →* (V ≃ₗᵢ[ℝ] V))
    (hirr : IsIrreducibleRep σ)
    (ψ : V →ₗ[ℝ] U) (hinj : Function.Injective ψ)
    (hψ : ∀ k x, ψ (σ k x) = τ k (ψ x)) :
    ∃ j : V →ₗᵢ[ℝ] U, ∀ k x, j (σ k x) = τ k (j x) := by
  obtain ⟨hV, hsub⟩ := hirr
  obtain ⟨T, hT⟩ : ∃ T : V →ₗ[ℝ] V, ∀ x y, inner ℝ (T x) y = inner ℝ (ψ x) (ψ y) :=
    ⟨LinearMap.adjoint ψ.rangeRestrict ∘ₗ ψ.rangeRestrict, fun x y =>
      LinearMap.adjoint_inner_left ψ.rangeRestrict y (ψ.rangeRestrict x)⟩
  have hself : T.IsSymmetric := by
    intro x y
    calc inner ℝ (T x) y = inner ℝ (ψ x) (ψ y) := hT x y
      _ = inner ℝ (ψ y) (ψ x) := real_inner_comm _ _
      _ = inner ℝ (T y) x := (hT y x).symm
      _ = inner ℝ x (T y) := real_inner_comm _ _
  obtain ⟨r, hr⟩ : ∃ r : ℝ, Module.End.HasEigenvalue T r :=
    ⟨_, hself.hasEigenvalue_iSup_of_finiteDimensional⟩
  have hcommute : ∀ k x, T (σ k x) = σ k (T x) := by
    intro k x
    apply ext_inner_right ℝ
    intro y
    obtain ⟨z, rfl⟩ := (σ k).surjective y
    calc inner ℝ (T (σ k x)) (σ k z) = inner ℝ (τ k (ψ x)) (τ k (ψ z)) := by
          rw [hT, hψ, hψ]
      _ = inner ℝ (T x) z := by rw [LinearIsometryEquiv.inner_map_map, hT]
      _ = inner ℝ (σ k (T x)) (σ k z) := by rw [LinearIsometryEquiv.inner_map_map]
  -- `T` is multiplication by its eigenvalue
  have hscalar : ∀ x, T x = r • x := by
    have hstable : ∀ k, ∀ x ∈ Module.End.eigenspace T r,
        σ k x ∈ Module.End.eigenspace T r := by
      intro k x hx
      have hx' := Module.End.mem_eigenspace_iff.1 hx
      exact Module.End.mem_eigenspace_iff.2 (by rw [hcommute, hx', map_smul])
    have hwhole : Module.End.eigenspace T r = ⊤ := (hsub _ hstable).resolve_left hr
    intro x
    have hx : x ∈ Module.End.eigenspace T r := by
      rw [hwhole]
      exact Submodule.mem_top
    exact Module.End.mem_eigenspace_iff.1 hx
  have hnormsq : ∀ x, ‖ψ x‖ ^ 2 = r * ‖x‖ ^ 2 := by
    intro x
    calc ‖ψ x‖ ^ 2 = inner ℝ (ψ x) (ψ x) := (real_inner_self_eq_norm_sq _).symm
      _ = inner ℝ (r • x) x := by rw [← hT, hscalar]
      _ = r * ‖x‖ ^ 2 := by rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hrpos : 0 < r := by
    obtain ⟨a, ha⟩ := exists_ne (0 : V)
    have hψa : ψ a ≠ 0 := fun h0 => ha (hinj (by rw [h0, map_zero]))
    have hmul : 0 < r * ‖a‖ ^ 2 := by
      rw [← hnormsq]
      exact pow_pos (norm_pos_iff.2 hψa) 2
    exact pos_of_mul_pos_left hmul (sq_nonneg ‖a‖)
  obtain ⟨s, hs, hsr⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = r :=
    ⟨Real.sqrt r, Real.sqrt_pos.2 hrpos, Real.sq_sqrt hrpos.le⟩
  have hstretch : ∀ x, ‖ψ x‖ = s * ‖x‖ := by
    intro x
    refine (sq_eq_sq₀ (norm_nonneg (ψ x)) (mul_nonneg hs.le (norm_nonneg x))).1 ?_
    rw [hnormsq, mul_pow, hsr]
  refine ⟨⟨s⁻¹ • ψ, fun x => ?_⟩, fun k x => ?_⟩
  · change ‖s⁻¹ • ψ x‖ = ‖x‖
    calc ‖s⁻¹ • ψ x‖ = s⁻¹ * (s * ‖x‖) := by
          rw [norm_smul, hstretch, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
      _ = ‖x‖ := inv_mul_cancel_left₀ hs.ne' _
  · change s⁻¹ • ψ (σ k x) = τ k (s⁻¹ • ψ x)
    rw [hψ, map_smul]

omit [TopologicalSpace G] in
/-- Every representation of dimension one is irreducible. -/
theorem isIrreducibleRep_of_finrank_eq_one
    (σ : G →* (V ≃ₗᵢ[ℝ] V)) (hdim : Module.finrank ℝ V = 1) :
    IsIrreducibleRep σ := by
  haveI hfin : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hdim
  refine ⟨Module.nontrivial_of_finrank_eq_succ hdim, fun S _ => ?_⟩
  have hle := (Submodule.finrank_le S).trans_eq hdim
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h0 | h1
  · exact Or.inl (Submodule.finrank_eq_zero.1 h0)
  · exact Or.inr (Submodule.eq_top_of_finrank_eq (h1.trans hdim.symm))

/-- The sign representation of `ℤˣ` on `ℝ` is an example of an irreducible one. -/
theorem isIrreducibleRep_signRep :
    IsIrreducibleRep signRep := by
  apply isIrreducibleRep_of_finrank_eq_one
  exact Module.finrank_self ℝ

omit [TopologicalSpace G] in
/-- A trivial action on a space of dimension two or more is not irreducible: all lines are
invariant. -/
theorem not_isIrreducibleRep_one
    [FiniteDimensional ℝ V] (hdim : 1 < Module.finrank ℝ V) :
    ¬ IsIrreducibleRep
      (1 : G →* (V ≃ₗᵢ[ℝ] V)) := by
  intro hirr
  haveI hV : Nontrivial V := hirr.1
  obtain ⟨a, ha⟩ := exists_ne (0 : V)
  have hone := finrank_span_singleton (K := ℝ) ha
  cases hirr.2 (ℝ ∙ a) (fun k x hx => by simpa using hx) with
  | inl hzero => exact ha (Submodule.span_singleton_eq_bot.1 hzero)
  | inr hfull =>
    rw [hfull, finrank_top] at hone
    exact hdim.ne' hone

omit [TopologicalSpace G] in
/-- Suppose `V` is the line through a vector `a`, on which `G` acts through scalars `χ : G → ℝ`, and
suppose `G` acts on a nonzero vector `b` of a second orthogonal representation through the same
scalars. Sending `a / ‖a‖` to `b / ‖b‖` then defines an equivariant linear isometry on `V`. -/
theorem exists_equivariant_of_line
    (τ : G →* (U ≃ₗᵢ[ℝ] U)) (σ : G →* (V ≃ₗᵢ[ℝ] V))
    (a : V) (ha : a ≠ 0) (hspan : (ℝ ∙ a) = ⊤)
    (b : U) (hb : b ≠ 0)
    (χ : G → ℝ) (hσ : ∀ k, σ k a = χ k • a) (hτ : ∀ k, τ k b = χ k • b) :
    ∃ j : V →ₗᵢ[ℝ] U, ∀ k x, j (σ k x) = τ k (j x) := by
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have hnb : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb
  have hline : ∀ x : V, ∃ c : ℝ, c • a = x := by
    intro x
    have hx : x ∈ (ℝ ∙ a) := by
      rw [hspan]
      exact Submodule.mem_top
    exact Submodule.mem_span_singleton.1 hx
  obtain ⟨F, hF⟩ : ∃ F : V →ₗ[ℝ] U,
      ∀ c : ℝ, F (c • a) = (c * (‖a‖ * ‖b‖⁻¹)) • b := by
    refine ⟨(‖a‖⁻¹ * ‖b‖⁻¹) • (innerₛₗ ℝ a).smulRight b, fun c => ?_⟩
    have hcancel : ‖a‖⁻¹ * ‖a‖ ^ 2 = ‖a‖ := by
      rw [sq, inv_mul_cancel_left₀ hna]
    change (‖a‖⁻¹ * ‖b‖⁻¹) • inner ℝ a (c • a) • b = _
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, smul_smul]
    congr 1
    linear_combination (c * ‖b‖⁻¹) * hcancel
  refine ⟨⟨F, fun x => ?_⟩, fun k x => ?_⟩
  · obtain ⟨c, rfl⟩ := hline x
    rw [hF]
    simp only [norm_smul, norm_mul, norm_inv, norm_norm]
    linear_combination (‖c‖ * ‖a‖) * inv_mul_cancel₀ hnb
  · obtain ⟨c, rfl⟩ := hline x
    have hmove : σ k (c • a) = (c * χ k) • a := by
      rw [map_smul, hσ, smul_smul]
    change F (σ k (c • a)) = τ k (F (c • a))
    rw [hmove, hF, hF, map_smul, hτ, smul_smul, mul_right_comm]

end Irreducible

/-- **The source's form of completeness.** Completeness of a `G`-universe means exactly that every
irreducible finite-dimensional orthogonal representation of `G` is isomorphic to a subrepresentation
of it, in other words maps to it by an injective equivariant linear map. (Such maps are isometries
up to scale, and general representations reduce to irreducible ones.)
Catalogue: ht-def-g-universe. -/
theorem isComplete_iff_irreducible_subrepresentation
    (𝒱 : GUniverse G U) : 𝒱.IsComplete ↔
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        (σ : G →* (E ≃ₗᵢ[ℝ] E)), (∀ x, Continuous fun k => σ k x) → IsIrreducibleRep σ →
        ∃ ψ : E →ₗ[ℝ] U, Function.Injective ψ ∧ ∀ k x, ψ (σ k x) = 𝒱.act k (ψ x) := by
  refine ⟨?_, fun hsub => (isComplete_iff_irreducible 𝒱).2 ?_⟩
  · intro hcomplete E _ _ _ σ hσ _
    obtain ⟨j, hj⟩ := hcomplete E σ hσ
    exact ⟨j.toLinearMap, j.injective, hj⟩
  · intro E _ _ _ σ hσ hirr
    obtain ⟨ψ, hinj, hψ⟩ := hsub E σ hσ hirr
    exact exists_isometry_of_injective 𝒱.act σ hirr ψ hinj hψ

/-- **Completeness for `ℤ/2`.** Up to isomorphism `ℤˣ` has two irreducible orthogonal
representations, the trivial line and the sign line, and the trivial one lies in every universe.
Hence a `ℤˣ`-universe is complete if and only if it contains a sign line, that is, some nonzero
vector which `-1` negates.
Catalogue: ht-def-g-universe. -/
theorem isComplete_iff_exists_sign
    (𝒱 : GUniverse ℤˣ U) :
    𝒱.IsComplete ↔ ∃ b : U, b ≠ 0 ∧ 𝒱.act (-1) b = -b := by
  constructor
  · intro hcomplete
    obtain ⟨j, hj⟩ := hcomplete ℝ signRep fun _ => continuous_of_discreteTopology
    refine ⟨j 1, fun hzero => ?_, ?_⟩
    · exact (one_ne_zero : (1 : ℝ) ≠ 0) (j.injective (hzero.trans (map_zero j).symm))
    · rw [← hj, ← map_neg]
      congr 1
  · rintro ⟨b, hb, hneg⟩
    refine (isComplete_iff_irreducible 𝒱).2 ?_
    intro E _ _ _ σ _ hirr
    haveI hE : Nontrivial E := hirr.1
    -- an eigenvector common to all of `ℤˣ` spans the irreducible representation
    have hline : ∀ (a : E) (χ : ℤˣ → ℝ), a ≠ 0 → (∀ k, σ k a = χ k • a) → (ℝ ∙ a) = ⊤ := by
      intro a χ ha hχ
      have hstable : ∀ k, ∀ x ∈ (ℝ ∙ a), σ k x ∈ (ℝ ∙ a) := by
        intro k x hx
        rcases Submodule.mem_span_singleton.1 hx with ⟨c, rfl⟩
        rw [map_smul, hχ, smul_smul]
        exact Submodule.mem_span_singleton.2 ⟨_, rfl⟩
      exact (hirr.2 (ℝ ∙ a) hstable).resolve_left
        fun hbot => ha (Submodule.span_singleton_eq_bot.1 hbot)
    have hinvol : ∀ x, σ (-1) (σ (-1) x) = x := by
      intro x
      change (σ (-1) * σ (-1)) x = x
      rw [← map_mul]
      simp
    obtain ⟨a, ha⟩ := exists_ne (0 : E)
    by_cases hsum : a + σ (-1) a = 0
    · -- `a` is negated by `-1`: the sign line
      have ha' : σ (-1) a = -a := eq_neg_of_add_eq_zero_right hsum
      have hsource : ∀ k : ℤˣ, σ k a = ((k : ℤ) : ℝ) • a := by
        intro k
        rcases Int.units_eq_one_or k with rfl | rfl
        · simp
        · simp [ha']
      have htarget : ∀ k : ℤˣ, 𝒱.act k b = ((k : ℤ) : ℝ) • b := by
        intro k
        rcases Int.units_eq_one_or k with rfl | rfl
        · simp
        · simp [hneg]
      exact exists_equivariant_of_line 𝒱.act σ a ha
        (hline a (fun k => ((k : ℤ) : ℝ)) ha hsource) b hb
        (fun k => ((k : ℤ) : ℝ)) hsource htarget
    · -- the symmetrised vector is nonzero and fixed: the trivial line
      obtain ⟨b₀, hb₀, hfixed⟩ := 𝒱.exists_fixed
      have hswap : σ (-1) (a + σ (-1) a) = a + σ (-1) a := by
        rw [map_add, hinvol, add_comm]
      have hone : ∀ k : ℤˣ, σ k (a + σ (-1) a) = (1 : ℝ) • (a + σ (-1) a) := by
        intro k
        rcases Int.units_eq_one_or k with rfl | rfl
        · simp
        · rw [one_smul]
          exact hswap
      exact exists_equivariant_of_line 𝒱.act σ _ hsum
        (hline _ (fun _ => 1) hsum hone) b₀ hb₀ (fun _ => 1) hone
        fun k => by rw [hfixed, one_smul]

/-- **Infinite multiplicity.** Each finite-dimensional subrepresentation `S` of a `G`-universe
occurs infinitely often in it: there is a sequence `J 0, J 1, …` of equivariant isometric
embeddings of `S` with mutually orthogonal images. One builds it recursively, placing each new copy
in the orthogonal complement of the sum of those already chosen.
Catalogue: ht-def-g-universe. -/
theorem exists_pairwise_orthogonal_copies
    (𝒱 : GUniverse G U) (S : Submodule ℝ U) [FiniteDimensional ℝ S]
    (hS : ∀ k, ∀ x ∈ S, 𝒱.act k x ∈ S) :
    ∃ J : ℕ → (S →ₗᵢ[ℝ] U),
      (∀ m k (x y : S), (y : U) = 𝒱.act k x → J m y = 𝒱.act k (J m x)) ∧
        ∀ m n, m ≠ n → ∀ x y : S, inner ℝ (J m x) (J n y) = 0 := by
  have hcopy : ∀ T : {T : Submodule ℝ U // FiniteDimensional ℝ T}, ∃ j : S →ₗᵢ[ℝ] U,
      (∀ k (x y : S), (y : U) = 𝒱.act k x → j y = 𝒱.act k (j x)) ∧ ∀ x, j x ∈ T.1ᗮ :=
    fun T => 𝒱.exists_copy S T.1 inferInstance T.2 hS
  choose next hequiv hperp using hcopy
  -- `stage m` is the sum of the first `m` copies
  let stage : ℕ → {T : Submodule ℝ U // FiniteDimensional ℝ T} := fun m =>
    Nat.rec ⟨⊥, inferInstance⟩ (fun _ T => ⟨T.1 ⊔ LinearMap.range (next T).toLinearMap,
      haveI := T.2; inferInstance⟩) m
  have hstage : ∀ m, (stage (m + 1)).1 =
      (stage m).1 ⊔ LinearMap.range (next (stage m)).toLinearMap :=
    fun _ => rfl
  have hmono : ∀ m n, m ≤ n → (stage m).1 ≤ (stage n).1 := by
    intro m n hmn
    refine monotone_nat_of_le_succ (f := fun i => (stage i).1) (fun i => ?_) hmn
    change (stage i).1 ≤ (stage (i + 1)).1
    rw [hstage i]
    exact le_sup_left
  have hlt : ∀ m n, m < n → ∀ x y : S,
      inner ℝ (next (stage m) x) (next (stage n) y) = 0 := by
    intro m n hmn x y
    have hin : next (stage m) x ∈ (stage (m + 1)).1 := by
      rw [hstage m]
      exact Submodule.mem_sup_right (LinearMap.mem_range_self _ x)
    exact Submodule.inner_right_of_mem_orthogonal (hmono (m + 1) n hmn hin)
      (hperp (stage n) y)
  refine ⟨fun m => next (stage m), fun m => hequiv (stage m), fun m n hne x y => ?_⟩
  rcases lt_or_gt_of_ne hne with hmn | hnm
  · exact hlt m n hmn x y
  · exact (real_inner_comm _ _).trans (hlt n m hnm y x)

section SingleSign

variable {Q : Type u}
variable [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- A single sign line is not enough: for no `Q` (not even `ℝ^∞`) is `Q ⊕ ℝ^σ` a `ℤˣ`-universe.
Precisely, no `ℤˣ`-universe structure on `Q ⊕ ℝ` lets `-1` act by `(x, t) ↦ (x, -t)`. Otherwise
the subrepresentation `0 ⊕ ℝ` would have a copy orthogonal to itself, whereas `-1` fixes every
vector orthogonal to `0 ⊕ ℝ`. Subrepresentations have to occur infinitely often, and this one
occurs once.
Catalogue: ht-def-g-universe. -/
theorem not_gUniverse_of_single_sign_line : ¬ ∃ 𝒱 : GUniverse ℤˣ (WithLp 2 (Q × ℝ)),
    ∀ z, 𝒱.act (-1) z = WithLp.toLp 2 (z.fst, -z.snd) := by
  rintro ⟨𝒱, hflipAct⟩
  set a : WithLp 2 (Q × ℝ) := WithLp.toLp 2 (0, 1) with ha
  have hmem : a ∈ (ℝ ∙ a) := Submodule.mem_span_singleton_self a
  have hnega : 𝒱.act (-1) a = -a := by
    rw [hflipAct]
    refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_)
    · simp [ha]
    · simp [ha]
  have hstable : ∀ k, ∀ x ∈ (ℝ ∙ a), 𝒱.act k x ∈ (ℝ ∙ a) := by
    intro k x hx
    rcases Submodule.mem_span_singleton.1 hx with ⟨c, rfl⟩
    rcases Int.units_eq_one_or k with rfl | rfl
    · simpa using Submodule.smul_mem _ c hmem
    · rw [map_smul, hnega]
      exact Submodule.smul_mem _ _ (Submodule.neg_mem _ hmem)
  obtain ⟨j, hj, hperp⟩ :=
    𝒱.exists_copy (ℝ ∙ a) (ℝ ∙ a) inferInstance inferInstance hstable
  let a₁ : (ℝ ∙ a) := ⟨a, hmem⟩
  -- the copy of `a` has no sign coordinate, so `-1` fixes it
  have hsnd : (j a₁).snd = 0 := by
    have horth := Submodule.inner_right_of_mem_orthogonal hmem (hperp a₁)
    rw [WithLp.prod_inner_apply] at horth
    simpa [ha] using horth
  have hstays : 𝒱.act (-1) (j a₁) = j a₁ := by
    rw [hflipAct]
    exact (WithLp.ext_iff 2).2 (Prod.ext rfl (by simp [hsnd]))
  -- by equivariance `-1` also negates it, so it vanishes
  have hflip : j (-a₁) = 𝒱.act (-1) (j a₁) := hj (-1) a₁ (-a₁) (by simp [a₁, hnega])
  rw [hstays, map_neg] at hflip
  have hdouble : (2 : ℝ) • j a₁ = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.2 hflip.symm
  have hzero : j a₁ = 0 := (smul_eq_zero.1 hdouble).resolve_left two_ne_zero
  have ha₁ : a₁ = 0 := j.injective (hzero.trans (map_zero j).symm)
  have ha0 : a = 0 := congrArg Subtype.val ha₁
  have hcoord := congrArg WithLp.snd ha0
  simp [ha] at hcoord

end SingleSign

/-- A finite-dimensional representation is never a `G`-universe, since the dimension of a universe
is countably infinite.
Catalogue: ht-def-g-universe. -/
theorem not_nonempty_gUniverse_of_finiteDimensional
    [FiniteDimensional ℝ U] : ¬ Nonempty (GUniverse G U) := by
  rintro ⟨𝒱⟩
  exact (Module.rank_lt_aleph0 ℝ U).ne 𝒱.isUniverse.rank_eq_aleph0

/-- A point of `J(U, U')` is fixed by conjugation exactly when it is a `G`-linear isometry.
Catalogue: ht-def-conjugation-g-action-on-the-space-of-linear-isometries-u-u. -/
theorem conj_eq_self_iff
    (𝒱 : GUniverse G U) (𝒱' : GUniverse G U')
    (j : LinearIsometrySpace U U') :
    (∀ k, 𝒱.conj 𝒱' k j = j) ↔
      ∀ k x, j.toLinearIsometry (𝒱.act k x) = 𝒱'.act k (j.toLinearIsometry x) := by
  refine ⟨fun hfixed k x => ?_, fun hequiv k => ?_⟩
  · have hval := congrArg
      (fun i : LinearIsometrySpace U U' => i.toLinearIsometry (𝒱.act k x)) (hfixed k)
    simp [GUniverse.conj, LinearIsometryEquiv.coe_inv] at hval
    exact hval.symm
  · refine congrArg LinearIsometrySpace.mk (LinearIsometry.ext fun x => ?_)
    have hval := hequiv k (𝒱.act k⁻¹ x)
    simp [LinearIsometryEquiv.coe_inv] at hval
    simp [LinearIsometryEquiv.coe_inv, ← hval]

/-- If `G` acts trivially on both universes, then it acts trivially by conjugation.
Catalogue: ht-def-conjugation-g-action-on-the-space-of-linear-isometries-u-u. -/
theorem conj_of_isTrivial
    {𝒱 : GUniverse G U} {𝒱' : GUniverse G U'}
    (htriv : 𝒱.IsTrivial) (htriv' : 𝒱'.IsTrivial)
    (k : G) (j : LinearIsometrySpace U U') :
    𝒱.conj 𝒱' k j = j := by
  refine (conj_eq_self_iff 𝒱 𝒱' j).2 (fun l x => ?_) k
  rw [htriv l x, htriv' l]

/-- `G`-fixed points are carried to `G`-fixed points by any map of `G`-prespectra.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem hom_map_fixed {𝒱 : GUniverse G U}
    {E F : GPrespectrum.{w, u, v} 𝒱} (φ : E ⟶ F) (S : 𝒱.indexingSet)
    (p : E.space S) (hp : ∀ k, E.act S k p = p) (k : G) :
    F.act S k (φ.toHom.map S p) = φ.toHom.map S p := by
  rw [← φ.map_act, hp k]

/-- The structure map sends a pair of `G`-fixed points `p`, `b` to a `G`-fixed point `σ(p, b)`.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem structureMap_fixed
    {𝒱 : GUniverse G U} (E : GPrespectrum.{w, u, v} 𝒱)
    (S T : 𝒱.indexingSet) (hST : S.1 ≤ T.1)
    (p : E.space S) (b : ↥(T.1 ⊓ S.1ᗮ))
    (hp : ∀ k, E.act S k p = p) (hb : ∀ k, 𝒱.act k b = b) (k : G) :
    E.act T k (E.structureMap S T hST (p, .some b)) =
      E.structureMap S T hST (p, .some b) := by
  have hmove := E.structureMap_act S T hST k p b b (hb k).symm
  rw [hp k] at hmove
  exact hmove.symm

/-- For a `G`-spectrum each adjoint structure map is a homeomorphism, which is more than being a
continuous bijection.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem exists_homeomorph_adjoint
    {𝒱 : GUniverse G U} (D : GSpectrum.{w, u, v} 𝒱)
    (S T : 𝒱.indexingSet) (hST : S.1 ≤ T.1) :
    ∃ η : D.obj.space S ≃ₜ
        ContinuousMap.BasedMap (∞ : OnePoint ↥(T.1 ⊓ S.1ᗮ)) (D.obj.base T),
      ⇑η = D.obj.adjointStructureMap S T hST := by
  refine ⟨(D.2 S T hST).homeomorph, ?_⟩
  rfl

/-- The structure maps of a naive `G`-spectrum satisfy `σ(k p, b) = k σ(p, b)`: the sphere
coordinate is not moved by `G`.
Catalogue: ht-def-naive-equivariant-spectrum. -/
theorem naive_structureMap_act
    (D : NaiveGSpectrum.{w, u, v} G U)
    (S T : D.indexUniverse.indexingSet) (hST : S.1 ≤ T.1)
    (k : G) (p : D.spectrum.obj.space S) (b : ↥(T.1 ⊓ S.1ᗮ)) :
    D.spectrum.obj.structureMap S T hST (D.spectrum.obj.act S k p, .some b) =
      D.spectrum.obj.act T k (D.spectrum.obj.structureMap S T hST (p, .some b)) := by
  have hb := D.isTrivial k b
  exact D.spectrum.obj.structureMap_act S T hST k p b b hb.symm

/-- A naive `ℤˣ`-spectrum is never indexed on a complete universe.
Catalogue: ht-def-naive-equivariant-spectrum. -/
theorem naive_not_isComplete
    (D : NaiveGSpectrum.{0, u, v} ℤˣ U) : ¬ D.indexUniverse.IsComplete :=
  not_isComplete_of_isTrivial D.isTrivial

variable {𝒰 : GUniverse G U}
variable {𝒰' : GUniverse G U'}

/-- If `p` and `b` are fixed by `G`, then so is `ρ_{S,T}(p, b)`.
Catalogue: ht-con-equivariant-category-g-u-u. -/
theorem rho_fixed
    (Ξ : GSpectrumFamily.{w, u, u', v} 𝒰 𝒰')
    (S T : 𝒰.indexingSet) (hST : S.1 ≤ T.1) (R : 𝒰'.indexingSet)
    (p : (Ξ.spectrum T).obj.space R) (b : ↥(T.1 ⊓ S.1ᗮ))
    (hp : ∀ k, (Ξ.spectrum T).obj.act R k p = p)
    (hb : ∀ k, 𝒰.act k b = b) (k : G) :
    (Ξ.spectrum S).obj.act R k ((Ξ.rho S T hST).map R (p, .some b)) =
      (Ξ.rho S T hST).map R (p, .some b) := by
  have hmove := Ξ.rho_act S T hST R k p b b (hb k).symm
  rw [hp k] at hmove
  exact hmove.symm

/-- Two maps from `E_S` to a spectrum agree once their composites with `ρ_{S,T}` agree.
Catalogue: ht-con-equivariant-category-g-u-u. -/
theorem hom_ext_rho
    (Ξ : GSpectrumFamily.{w, u, u', v} 𝒰 𝒰')
    (S T : 𝒰.indexingSet) (hST : S.1 ≤ T.1)
    (D : Spectrum.{u', v} 𝒰'.indexingSet)
    (φ φ' : (Ξ.spectrum S).obj.toPrespectrum ⟶ D.obj)
    (hφ : ∀ R, (φ.map R).comp ((Ξ.rho S T hST).map R) =
      (φ'.map R).comp ((Ξ.rho S T hST).map R)) :
    φ = φ' := by
  obtain ⟨_, _, hunique⟩ := Ξ.rho_universal S T hST D
    ⟨fun R => (φ.map R).comp ((Ξ.rho S T hST).map R),
      fun R b => by simp [(Ξ.rho S T hST).map_base_left, φ.map_base],
      fun R p => by simp [(Ξ.rho S T hST).map_base_right, φ.map_base],
      fun R R' hR p b => by simp [(Ξ.rho S T hST).map_structureMap, φ.map_structureMap]⟩
  have hfirst := hunique φ fun _ => rfl
  have hsecond := hunique φ' fun R => (hφ R).symm
  exact hfirst.trans hsecond.symm

/-- The component at `T` of a map of `G𝒮(U'; U)` determines its components at all `S ⊆ T`, because
the universal property of `ρ_{S,T}` leaves only one choice of `app_S` compatible with `app_T`.
Catalogue: ht-con-equivariant-category-g-u-u. -/
theorem familyHom_app_eq_of_app_eq
    {Ξ Ξ' : GSpectrumFamily.{w, u, u', v} 𝒰 𝒰'} (η θ : Ξ ⟶ Ξ')
    (S T : 𝒰.indexingSet) (hST : S.1 ≤ T.1)
    (hT : GSpectrumFamily.Hom.app η T = GSpectrumFamily.Hom.app θ T) :
    GSpectrumFamily.Hom.app η S = GSpectrumFamily.Hom.app θ S := by
  refine ObjectProperty.hom_ext _ (GPrespectrum.Hom.ext (hom_ext_rho Ξ S T hST
    ⟨(Ξ'.spectrum S).obj.toPrespectrum, (Ξ'.spectrum S).2⟩ _ _ fun R =>
      ContinuousMap.ext fun z => ?_))
  simp only [ContinuousMap.coe_comp, Function.comp_apply]
  rw [GSpectrumFamily.Hom.app_rho, GSpectrumFamily.Hom.app_rho, hT]

/-- A nonequivariant map `E → F` is fixed by conjugation exactly when it is a `G`-map.
Catalogue: ht-def-equivariant-twisted-function-spectrum-mapping-space. -/
theorem conjHom_eq_self_iff
    (E F : GPrespectrum.{w, u', v} 𝒰')
    (φ : E.toPrespectrum ⟶ F.toPrespectrum) :
    (∀ k, GPrespectrum.conjHom E F k φ = φ) ↔
      ∀ S k p, φ.map S (E.act S k p) = F.act S k (φ.map S p) := by
  refine ⟨fun hfixed S k p => ?_, fun hequiv k => ?_⟩
  · have hval := congrArg
      (fun ψ : E.toPrespectrum ⟶ F.toPrespectrum => ψ.map S (E.act S k p)) (hfixed k)
    change F.act S k (φ.map S (E.act S k⁻¹ (E.act S k p))) = φ.map S (E.act S k p) at hval
    rw [← E.act_mul, inv_mul_cancel, E.act_one] at hval
    exact hval.symm
  · refine Prespectrum.Hom.ext (funext fun S => ContinuousMap.ext fun p => ?_)
    change F.act S k (φ.map S (E.act S k⁻¹ p)) = φ.map S p
    rw [← hequiv, ← E.act_mul, mul_inv_cancel, E.act_one]

/-- Conjugation by `G` fixes the constant map, which is the basepoint of the mapping space.
Catalogue: ht-def-equivariant-twisted-function-spectrum-mapping-space. -/
theorem conjHom_constHom
    (E F : GPrespectrum.{w, u', v} 𝒰') (k : G) :
    GPrespectrum.conjHom E F k (Prespectrum.constHom E.toPrespectrum F.toPrespectrum) =
      Prespectrum.constHom _ _ := by
  refine Prespectrum.Hom.ext (funext fun S => ContinuousMap.ext fun _ => ?_)
  exact F.act_base S k

variable {A : Type*} [TopologicalSpace A]
variable [MulAction G A] [ContinuousSMul G A]
variable (α : C(A, LinearIsometrySpace U U'))

/-- Conjugating `k_{gt}` by `g` recovers `k_t`: `k_t = g⁻¹ k_{gt}(g -, g -)`.
Catalogue: ht-con-equivariant-twisted-half-smash-product. -/
theorem twistedHom_map_eq
    (E : GPrespectrum.{w, u, v} 𝒰)
    (F : GPrespectrum.{w, u', v} 𝒰')
    (μ : GTwistedHom 𝒰 𝒰' α E F) (k : G) (s : A)
    (S : 𝒰.indexingSet) (R : 𝒰'.indexingSet)
    (hs : twistImage α s S.1 ≤ R.1)
    (hks : twistImage α (k • s) S.1 ≤ R.1) (p : E.space S)
    (b : ↥(R.1 ⊓ (twistImage α s S.1)ᗮ))
    (c : ↥(R.1 ⊓ (twistImage α (k • s) S.1)ᗮ))
    (hc : (c : U') = 𝒰'.act k b) :
    F.act R k⁻¹ (μ.map (k • s) S R hks (E.act S k p, .some c)) =
      μ.map s S R hs (p, .some b) := by
  have hmove := μ.map_act k s S R hs hks p b c hc
  rw [hmove, ← F.act_mul, inv_mul_cancel, F.act_one]

variable [IsEmpty A]

/-- The only `G`-map `∅ ⋉ X → Y`, with no components to specify. -/
def emptyTwistedHom
    (E : GPrespectrum.{w, u, v} 𝒰)
    (F : GPrespectrum.{w, u', v} 𝒰') :
    GTwistedHom 𝒰 𝒰' α E F where
  map a := isEmptyElim a
  map_base a := isEmptyElim a
  map_infty a := isEmptyElim a
  map_right a := isEmptyElim a
  map_left a := isEmptyElim a
  map_act _ a := isEmptyElim a
  continuous_thom _ _ _ R _ := by
    refine (continuous_const (y := F.base R)).congr ?_
    rintro ⟨c, p⟩
    cases c using OnePoint.rec with
    | infty => rfl
    | coe d => exact isEmptyElim d.1.1

/-- Initiality of `∅ ⋉ E`: there is one and only one map from it to any given `G`-spectrum.
Catalogue: ht-con-equivariant-twisted-half-smash-product. -/
theorem halfSmash_existsUnique_of_isEmpty
    (hα : ∀ k a, α (k • a) = 𝒰.conj 𝒰' k (α a))
    (D : GSpectrum.{w, u, v} 𝒰)
    (M : GTwistedHalfSmash 𝒰 𝒰' α hα D)
    (D' : GSpectrum.{w, u', v} 𝒰') :
    ∃! φ : M.spectrum ⟶ D', True := by
  obtain ⟨θ, _, hunique⟩ := M.universal D' (emptyTwistedHom α D.obj D'.obj)
  refine ⟨θ, trivial, fun ψ _ => hunique ψ fun a => ?_⟩
  exact isEmptyElim a

/-- The identity is the sole endomorphism of `∅ ⋉ E`.
Catalogue: ht-con-equivariant-twisted-half-smash-product. -/
theorem halfSmash_endo_eq_id_of_isEmpty
    (hα : ∀ k a, α (k • a) = 𝒰.conj 𝒰' k (α a))
    (D : GSpectrum.{w, u, v} 𝒰)
    (M : GTwistedHalfSmash 𝒰 𝒰' α hα D)
    (ψ : M.spectrum ⟶ M.spectrum) :
    ψ = 𝟙 _ := by
  have hone := halfSmash_existsUnique_of_isEmpty α hα D M M.spectrum
  exact hone.unique trivial trivial

/-- Terminality of `F[∅, E')`: any given `G`-spectrum has one and only one map into it.
Catalogue: ht-con-equivariant-twisted-function-spectrum. -/
theorem function_existsUnique_of_isEmpty
    (hα : ∀ k a, α (k • a) = 𝒰.conj 𝒰' k (α a))
    (D' : GSpectrum.{w, u', v} 𝒰')
    (M : GTwistedFunction 𝒰 𝒰' α hα D')
    (D : GSpectrum.{w, u, v} 𝒰) :
    ∃! φ : D ⟶ M.spectrum, True := by
  obtain ⟨θ, _, hunique⟩ := M.universal D (emptyTwistedHom α D.obj D'.obj)
  refine ⟨θ, trivial, fun ψ _ => hunique ψ fun a => ?_⟩
  exact isEmptyElim a

/-- The identity is the sole endomorphism of `F[∅, E')`.
Catalogue: ht-con-equivariant-twisted-function-spectrum. -/
theorem function_endo_eq_id_of_isEmpty
    (hα : ∀ k a, α (k • a) = 𝒰.conj 𝒰' k (α a))
    (D' : GSpectrum.{w, u', v} 𝒰')
    (M : GTwistedFunction 𝒰 𝒰' α hα D')
    (ψ : M.spectrum ⟶ M.spectrum) :
    ψ = 𝟙 _ := by
  have hone := function_existsUnique_of_isEmpty α hα D' M M.spectrum
  exact hone.unique trivial trivial

section Point

/-- The `G`-prespectrum `*`, all of whose spaces `E_V` consist of a single point. -/
def pointGPrespectrum
    (𝒱 : GUniverse G U) :
    GPrespectrum.{w, u, v} 𝒱 where
  space := fun _ => PUnit
  base := fun _ => PUnit.unit
  structureMap := fun _ _ _ => ContinuousMap.const _ PUnit.unit
  structureMap_base := by intros; exact rfl
  structureMap_infty := by intros; exact rfl
  structureMap_self := by intros; exact rfl
  structureMap_trans := by intros; exact rfl
  act := fun _ _ p => p
  continuous_act := fun _ => continuous_snd
  act_one := by intros; exact rfl
  act_mul := by intros; exact rfl
  act_base := by intros; exact rfl
  structureMap_act := by intros; exact rfl

theorem isSpectrum_pointGPrespectrum
    (𝒱 : GUniverse G U) :
    GPrespectrum.IsSpectrum
      (pointGPrespectrum.{w, u, v} 𝒱) := by
  intro S T hST
  have htarget : Subsingleton (ContinuousMap.BasedMap
      (∞ : OnePoint ↥(T.1 ⊓ S.1ᗮ)) ((pointGPrespectrum.{w, u, v} 𝒱).base T)) :=
    ⟨fun φ ψ => Subtype.ext <| ContinuousMap.ext fun _ => rfl⟩
  refine ⟨continuous_of_const fun _ _ => Subsingleton.elim _ _, fun O _ => ?_,
    ⟨fun _ _ _ => rfl, fun ψ => ⟨PUnit.unit, Subsingleton.elim _ _⟩⟩⟩
  exact Subsingleton.set_cases (p := IsOpen) isOpen_empty isOpen_univ _

/-- The `G`-spectrum `*`, a point at every index. -/
def pointGSpectrum
    (𝒱 : GUniverse G U) :
    GSpectrum.{w, u, v} 𝒱 :=
  ⟨pointGPrespectrum 𝒱,
    isSpectrum_pointGPrespectrum 𝒱⟩

/-- The prespectrum map `* → Y` that hits the basepoint of each space. -/
def fromPointHom
    (E : GPrespectrum.{w, u, v} 𝒰) :
    (pointGPrespectrum.{w, u, v} 𝒰).toPrespectrum ⟶
      E.toPrespectrum where
  map := fun S => ContinuousMap.const _ (E.base S)
  map_base := fun _ => rfl
  map_structureMap := fun S T hST q =>
    (E.structureMap_base S T hST q.2).symm

theorem eq_fromPointHom
    (E : GPrespectrum.{w, u, v} 𝒰)
    (φ : (pointGPrespectrum.{w, u, v} 𝒰).toPrespectrum ⟶
      E.toPrespectrum) :
    φ = fromPointHom E :=
  Prespectrum.Hom.ext
    (funext fun S => ContinuousMap.ext fun _ => φ.map_base S)

/-- The map of `G`-spectra `* → Y`. -/
def fromPointGHom
    (D : GSpectrum.{w, u, v} 𝒰) :
    pointGSpectrum 𝒰 ⟶ D :=
  ObjectProperty.homMk
    ⟨fromPointHom D.obj,
      fun S _ _ => (D.obj.act_base S _).symm⟩

theorem eq_fromPointGHom
    (D : GSpectrum.{w, u, v} 𝒰)
    (φ : pointGSpectrum 𝒰 ⟶ D) :
    φ = fromPointGHom D := by
  refine ObjectProperty.hom_ext _ (GPrespectrum.Hom.ext ?_)
  exact eq_fromPointHom D.obj φ.hom.toHom

/-- The map of `G`-spectra `X → *`. -/
def toPointGHom
    (D : GSpectrum.{w, u, v} 𝒰) :
    D ⟶ pointGSpectrum 𝒰 :=
  ObjectProperty.homMk
    ⟨⟨fun _ => ContinuousMap.const _ PUnit.unit,
        fun _ => rfl, fun _ _ _ _ => rfl⟩,
      fun _ _ _ => rfl⟩

theorem eq_toPointGHom
    (D : GSpectrum.{w, u, v} 𝒰)
    (φ : D ⟶ pointGSpectrum 𝒰) :
    φ = toPointGHom D := by
  refine ObjectProperty.hom_ext _ (GPrespectrum.Hom.ext ?_)
  exact Prespectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => rfl)

/-- The `G`-map from `α ⋉ X` to the point. -/
def toPointTwistedHom
    (𝒱 : GUniverse G U) (𝒱' : GUniverse G U')
    {B : Type*} [TopologicalSpace B]
    [MulAction G B] [ContinuousSMul G B]
    (β : C(B, LinearIsometrySpace U U'))
    (E : GPrespectrum.{w, u, v} 𝒱) :
    GTwistedHom 𝒱 𝒱' β E
      (pointGPrespectrum.{w, u', v} 𝒱') where
  map := fun _ _ _ _ => ContinuousMap.const _ PUnit.unit
  map_base := by intros; exact rfl
  map_infty := by intros; exact rfl
  map_right := by intros; exact rfl
  map_left := by intros; exact rfl
  map_act := by intros; exact rfl
  continuous_thom := fun _ _ _ _ _ =>
    continuous_of_const fun _ _ => rfl

/-- The point of `J(ℝ^∞, ℝ^∞)` given by the identity isometry, as a map out of `*`. -/
def pointIdIso :
    C(PUnit.{1},
      LinearIsometrySpace realInfty realInfty) :=
  ContinuousMap.const PUnit.{1} ⟨LinearIsometry.id⟩

theorem pointIdIso_conj (k : Unit) (a : PUnit.{1}) :
    pointIdIso (k • a) =
      (trivialUniverse Unit).conj (trivialUniverse Unit) k (pointIdIso a) := by
  have hfix := conj_of_isTrivial isTrivial_trivialUniverse
    isTrivial_trivialUniverse k (pointIdIso a)
  exact hfix.symm

/-- Degenerate: with `G` trivial, the point regarded as a naive `G`-spectrum. -/
def pointNaiveGSpectrum :
    NaiveGSpectrum.{0, 0, 0} Unit realInfty :=
  ⟨trivialUniverse Unit,
    isTrivial_trivialUniverse,
    pointGSpectrum (trivialUniverse Unit)⟩

/-- Degenerate: with `G` trivial, the object of `G𝒮(U'; U)` whose `G`-spectra `E_V` are all the
point. -/
def pointGSpectrumFamily :
    GSpectrumFamily.{0, 0, 0, 0}
      (trivialUniverse Unit)
      (trivialUniverse Unit) where
  spectrum := fun _ => pointGSpectrum _
  rho := fun _ _ _ =>
    ⟨fun _ => ContinuousMap.const _ PUnit.unit,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  rho_act := by intros; exact rfl
  rho_universal := fun _ _ _ D μ =>
    ⟨⟨fun R => ContinuousMap.const _ (D.obj.base R),
        fun _ => rfl,
        fun R R' hR q => (D.obj.structureMap_base R R' hR q.2).symm⟩,
      fun R => ContinuousMap.ext fun q => (μ.map_base_left R q.2).symm,
      fun ψ _ => Prespectrum.Hom.ext
        (funext fun R => ContinuousMap.ext fun _ => ψ.map_base R)⟩
  rho_self := by intros; exact rfl
  rho_trans := by intros; exact rfl

/-- Degenerate: with `G` trivial, the identity on the point object of `G𝒮(U'; U)`. -/
def pointGSpectrumFamilyId :
    GSpectrumFamily.Hom
      pointGSpectrumFamily
      pointGSpectrumFamily :=
  CategoryStruct.id pointGSpectrumFamily

/-- Degenerate: with `G` trivial and `α : * → J(ℝ^∞, ℝ^∞)` picking out the identity, the
half-smash product `α ⋉ *` is the one-point `G`-spectrum. -/
def pointGTwistedHalfSmash :
    GTwistedHalfSmash
      (trivialUniverse Unit) (trivialUniverse Unit)
      pointIdIso pointIdIso_conj
      (pointGSpectrum.{0, 0, 0} _) where
  spectrum := pointGSpectrum (trivialUniverse Unit)
  unit := toPointTwistedHom _ _ pointIdIso _
  universal := fun D μ =>
    ⟨fromPointGHom D,
      fun a S R hS q => (μ.map_base a S R hS q.2).symm,
      fun ψ _ => eq_fromPointGHom D ψ⟩

/-- Degenerate: with `G` trivial and `α : * → J(ℝ^∞, ℝ^∞)` picking out the identity, the
function spectrum `F[α, *)` is the one-point `G`-spectrum. -/
def pointGTwistedFunction :
    GTwistedFunction
      (trivialUniverse Unit) (trivialUniverse Unit)
      pointIdIso pointIdIso_conj
      (pointGSpectrum.{0, 0, 0} _) where
  spectrum := pointGSpectrum (trivialUniverse Unit)
  counit := toPointTwistedHom _ _ pointIdIso _
  universal := fun D _ =>
    ⟨toPointGHom D,
      fun _ _ _ _ _ => rfl,
      fun ψ _ => eq_toPointGHom D ψ⟩

end Point

section Smash

variable {X Y Z : Type*}
variable [TopologicalSpace X] [TopologicalSpace Y]
variable [TopologicalSpace Z]

/-- Extends `φ : X × Y → Z` to a function `OnePoint X × OnePoint Y → OnePoint Z` whose value is
`∞` as soon as one of the two coordinates is `∞`, that is, on the wedge. -/
def smashExt
    (φ : X × Y → Z)
    (z : OnePoint X × OnePoint Y) :
    OnePoint Z :=
  z.1.elim ∞ fun x =>
    z.2.elim ∞ fun y => (φ (x, y) : OnePoint Z)

/-- Let `φ` be continuous, and suppose the preimage of each closed compact set is contained in a
product of two closed compact sets. Then `smashExt φ` is continuous. -/
theorem continuous_smashExt
    {φ : X × Y → Z}
    (hcont : Continuous φ)
    (hproper : ∀ C : Set Z, IsClosed C → IsCompact C →
      ∃ (L : Set X) (M : Set Y), IsClosed L ∧ IsCompact L ∧
        IsClosed M ∧ IsCompact M ∧ φ ⁻¹' C ⊆ L ×ˢ M) :
    Continuous (smashExt φ) := by
  -- first the points of the wedge, which all go to `∞`
  have hwedge : ∀ z : OnePoint X × OnePoint Y, z.1 = ∞ ∨ z.2 = ∞ →
      ContinuousAt (smashExt φ) z := by
    intro z hz
    have hvalue : smashExt φ z = ∞ := by
      obtain ⟨a, b⟩ := z
      cases a using OnePoint.rec with
      | infty => rfl
      | coe x =>
        have hb : b = ∞ := hz.resolve_left (OnePoint.coe_ne_infty x)
        subst hb
        rfl
    have hlim : Filter.Tendsto (smashExt φ) (𝓝 z) (𝓝 (∞ : OnePoint Z)) := by
      rw [hasBasis_nhds_infty.tendsto_right_iff]
      rintro C ⟨hCclosed, hCcompact⟩
      obtain ⟨L, M, hL, hL', hM, hM', hsub⟩ := hproper C hCclosed hCcompact
      have hLimage : IsClosed (OnePoint.some '' L : Set (OnePoint X)) :=
        isOpen_compl_iff.1 (isOpen_compl_image_coe.2 ⟨hL, hL'⟩)
      have hMimage : IsClosed (OnePoint.some '' M : Set (OnePoint Y)) :=
        isOpen_compl_iff.1 (isOpen_compl_image_coe.2 ⟨hM, hM'⟩)
      -- the complement of the closed box `L × M` is a neighbourhood of `z`
      have hnear : ((OnePoint.some '' L : Set (OnePoint X)) ×ˢ
          (OnePoint.some '' M : Set (OnePoint Y)))ᶜ ∈ 𝓝 z := by
        refine (hLimage.prod hMimage).isOpen_compl.mem_nhds fun hmem => ?_
        rcases hz with h | h
        · have hfst : z.1 ∈ (OnePoint.some '' L : Set (OnePoint X)) := hmem.1
          rw [h] at hfst
          exact infty_notMem_image_coe hfst
        · have hsnd : z.2 ∈ (OnePoint.some '' M : Set (OnePoint Y)) := hmem.2
          rw [h] at hsnd
          exact infty_notMem_image_coe hsnd
      filter_upwards [hnear] with r hr
      obtain ⟨a, b⟩ := r
      cases a using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe x =>
        cases b using OnePoint.rec with
        | infty => exact Or.inr rfl
        | coe y =>
          refine Or.inl ⟨φ (x, y), fun hC => ?_, rfl⟩
          have hbox : (x, y) ∈ L ×ˢ M := hsub hC
          exact hr ⟨⟨x, hbox.1, rfl⟩, ⟨y, hbox.2, rfl⟩⟩
    rw [ContinuousAt, hvalue]
    exact hlim
  refine continuous_iff_continuousAt.2 fun z => ?_
  obtain ⟨a, b⟩ := z
  cases a using OnePoint.rec with
  | infty => exact hwedge _ (Or.inl rfl)
  | coe x =>
    cases b using OnePoint.rec with
    | infty => exact hwedge _ (Or.inr rfl)
    | coe y =>
      -- elsewhere, read the map in the open chart `X × Y`, where it is `φ`
      have hchart : 𝓝 ((x : OnePoint X), (y : OnePoint Y)) =
          Filter.map (fun p : X × Y => ((p.1 : OnePoint X), (p.2 : OnePoint Y)))
            (𝓝 (x, y)) := by
        rw [nhds_prod_eq, nhds_prod_eq, nhds_coe_eq, nhds_coe_eq,
          Filter.prod_map_map_eq]
      have hlocal : ContinuousAt (fun p : X × Y => (φ p : OnePoint Z)) (x, y) :=
        (continuous_coe.comp hcont).continuousAt
      rw [ContinuousAt, hchart]
      exact Filter.tendsto_map'_iff.2 hlocal

/-- The second projection `X × Y → Y` carries `coclosedCompact` to `coclosedCompact` whenever `X`
is compact. -/
theorem tendsto_snd_coclosedCompact
    [CompactSpace X] :
    Filter.Tendsto
      (Prod.snd : X × Y → Y)
      (Filter.coclosedCompact (X × Y))
      (Filter.coclosedCompact Y) := by
  refine (Filter.hasBasis_coclosedCompact.tendsto_iff
    Filter.hasBasis_coclosedCompact).2 ?_
  intro C hC
  exact ⟨Set.univ ×ˢ C,
    ⟨isClosed_univ.prod hC.1, isCompact_univ.prod hC.2⟩,
    fun _ hz hzC => hz ⟨trivial, hzC⟩⟩

end Smash

section Sphere

variable {G : Type w} [Group G]
variable [TopologicalSpace G] {U : Type u}
variable [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]

/-- For orthogonal `x` and `a`, neither `‖x‖` nor `‖a‖` exceeds `‖x + a‖`. -/
theorem norm_le_of_inner_eq_zero
    {x a : U} (hxa : inner ℝ x a = 0) :
    ‖x‖ ≤ ‖x + a‖ ∧
      ‖a‖ ≤ ‖x + a‖ := by
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_real hxa
  constructor <;>
    nlinarith [norm_nonneg (x + a), norm_nonneg x, norm_nonneg a]

/-- When `V ⊆ W`, the sum `(x, a) ↦ x + a` as a map `V × (W - V) → W`. -/
def sumMap
    (S T : Submodule ℝ U) (hST : S ≤ T) :
    ↥S × ↥(T ⊓ Sᗮ) → ↥T :=
  fun p => ⟨p.1 + p.2, add_mem (hST p.1.2) p.2.2.1⟩

theorem continuous_sumMap
    (S T : Submodule ℝ U) (hST : S ≤ T) :
    Continuous (sumMap S T hST) := by
  have hcoe : Continuous fun p : ↥S × ↥(T ⊓ Sᗮ) => (p.1 : U) + (p.2 : U) :=
    Continuous.add (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)
  exact Continuous.subtype_mk hcoe _

/-- The preimage of a compactum under `sumMap` is contained in a product of two closed balls. -/
theorem sumMap_proper
    (S T : Submodule ℝ U)
    [FiniteDimensional ℝ T] (hST : S ≤ T)
    (C : Set ↥T) (_ : IsClosed C) (hC : IsCompact C) :
    ∃ (L : Set ↥S) (M : Set ↥(T ⊓ Sᗮ)), IsClosed L ∧ IsCompact L ∧
      IsClosed M ∧ IsCompact M ∧ sumMap S T hST ⁻¹' C ⊆ L ×ˢ M := by
  haveI hfinS : FiniteDimensional ℝ S :=
    Submodule.finiteDimensional_of_le hST
  haveI hfinR : FiniteDimensional ℝ ↥(T ⊓ Sᗮ) :=
    Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨ρ, hρ⟩ := hC.isBounded.subset_closedBall 0
  refine ⟨Metric.closedBall 0 ρ, Metric.closedBall 0 ρ,
    Metric.isClosed_closedBall, isCompact_closedBall 0 ρ,
    Metric.isClosed_closedBall, isCompact_closedBall 0 ρ, fun p hp => ?_⟩
  have hmem := hρ hp
  rw [mem_closedBall_zero_iff] at hmem
  have hnorm : ‖(p.1 : U) + (p.2 : U)‖ ≤ ρ := hmem
  have hperp : inner ℝ (p.1 : U) (p.2 : U) = 0 :=
    Submodule.inner_right_of_mem_orthogonal p.1.2 p.2.2.2
  have hparts := norm_le_of_inner_eq_zero hperp
  exact ⟨mem_closedBall_zero_iff.2 (hparts.1.trans hnorm),
    mem_closedBall_zero_iff.2 (hparts.2.trans hnorm)⟩

/-- The structure map `i_{V,W} : S^V ∧ S^{W-V} → S^W` of the sphere, induced by
`(x, a) ↦ x + a`. -/
def sphereStructureMap
    (S T : Submodule ℝ U)
    [FiniteDimensional ℝ T] (hST : S ≤ T) :
    C(OnePoint ↥S × OnePoint ↥(T ⊓ Sᗮ), OnePoint ↥T) where
  toFun := smashExt (sumMap S T hST)
  continuous_toFun :=
    continuous_smashExt
      (continuous_sumMap S T hST) (sumMap_proper S T hST)

variable (𝒱 : GUniverse G U)

/-- The homeomorphism of an indexing space `V` of `𝒰` given by the action of `g`. -/
def actHomeo
    (S : 𝒱.indexingSet) (g : G) :
    ↥S.1 ≃ₜ ↥S.1 where
  toFun := fun x => ⟨𝒱.act g x, S.2.2 g x x.2⟩
  invFun := fun x => ⟨𝒱.act g⁻¹ x, S.2.2 g⁻¹ x x.2⟩
  left_inv := fun x => by
    have hinv : 𝒱.act g⁻¹ * 𝒱.act g = 1 :=
      calc 𝒱.act g⁻¹ * 𝒱.act g = 𝒱.act (g⁻¹ * g) := (map_mul 𝒱.act g⁻¹ g).symm
        _ = 1 := by rw [inv_mul_cancel, map_one]
    have hx := DFunLike.congr_fun hinv (x : U)
    exact Subtype.ext hx
  right_inv := fun x => by
    have hinv : 𝒱.act g * 𝒱.act g⁻¹ = 1 :=
      calc 𝒱.act g * 𝒱.act g⁻¹ = 𝒱.act (g * g⁻¹) := (map_mul 𝒱.act g g⁻¹).symm
        _ = 1 := by rw [mul_inv_cancel, map_one]
    have hx := DFunLike.congr_fun hinv (x : U)
    exact Subtype.ext hx
  continuous_toFun :=
    ((𝒱.act g).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((𝒱.act g⁻¹).continuous.comp continuous_subtype_val).subtype_mk _

/-- The action of `g` on `S^V`: extend `g : V → V` by fixing `∞`. -/
def sphereAct
    (S : 𝒱.indexingSet) (g : G) :
    OnePoint ↥S.1 → OnePoint ↥S.1 :=
  (actHomeo 𝒱 S g).onePointCongr

variable [DiscreteTopology G]

/-- The sphere `G`-prespectrum of a `G`-universe. Its value at an indexing space `V` is `S^V`,
with `G` acting through its action on `U`, and its structure maps are `i_{V,W}(x, a) = x + a`. -/
def sphereGPrespectrum :
    GPrespectrum.{w, u, u} 𝒱 where
  space := fun S => OnePoint ↥S.1
  base := fun _ => ∞
  structureMap := fun S T hST =>
    have hfin := T.2.1
    sphereStructureMap S.1 T.1 hST
  structureMap_base := fun _ _ _ _ => rfl
  structureMap_infty := fun _ _ _ z => by
    cases z using OnePoint.rec <;> rfl
  structureMap_self := fun _ z => by
    cases z using OnePoint.rec with
    | infty => rfl
    | coe y =>
      refine congrArg OnePoint.some ?_
      exact Subtype.ext (add_zero (y : U))
  structureMap_trans := fun _ _ _ _ _ z b c => by
    cases z using OnePoint.rec with
    | infty => rfl
    | coe y =>
      refine congrArg OnePoint.some ?_
      exact Subtype.ext (add_assoc (y : U) b c)
  act := sphereAct 𝒱
  continuous_act := fun S =>
    continuous_prod_of_discrete_left.2
      fun g => (actHomeo 𝒱 S g).onePointCongr.continuous
  act_one := fun _ z => by
    cases z using OnePoint.rec with
    | infty => rfl
    | coe y =>
      have hone := DFunLike.congr_fun (map_one 𝒱.act) (y : U)
      refine congrArg OnePoint.some ?_
      exact Subtype.ext hone
  act_mul := fun _ g k z => by
    cases z using OnePoint.rec with
    | infty => rfl
    | coe y =>
      have hmul := DFunLike.congr_fun (map_mul 𝒱.act g k) (y : U)
      refine congrArg OnePoint.some ?_
      exact Subtype.ext hmul
  act_base := fun _ _ => rfl
  structureMap_act := fun _ _ _ g z b c hc => by
    cases z using OnePoint.rec with
    | infty => rfl
    | coe y =>
      have hval : 𝒱.act g y + c = 𝒱.act g (y + b) := by
        rw [map_add, hc]
      refine congrArg OnePoint.some ?_
      exact Subtype.ext hval

end Sphere

section Orbit

variable {G : Type u}
variable [TopologicalSpace G] {U : Type u}
variable [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]

/-- The map `(G × V) × (W - V) → G × W` that adds in the second factor:
`((t, x), a) ↦ (t, x + a)`. -/
def orbitSumMap
    (S T : Submodule ℝ U) (hST : S ≤ T) :
    (G × ↥S) × ↥(T ⊓ Sᗮ) → G × ↥T :=
  fun p => (p.1.1, sumMap S T hST (p.1.2, p.2))

theorem continuous_orbitSumMap
    (S T : Submodule ℝ U) (hST : S ≤ T) :
    Continuous (orbitSumMap (G := G) S T hST) := by
  have hregroup : Continuous fun p : (G × ↥S) × ↥(T ⊓ Sᗮ) => (p.1.2, p.2) :=
    (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have hsum := (continuous_sumMap S T hST).comp hregroup
  exact (continuous_fst.comp continuous_fst).prodMk hsum

variable [Finite G]

theorem orbitSumMap_proper
    (S T : Submodule ℝ U)
    [FiniteDimensional ℝ T] (hST : S ≤ T)
    (C : Set (G × ↥T)) (_ : IsClosed C) (hC : IsCompact C) :
    ∃ (L : Set (G × ↥S)) (M : Set ↥(T ⊓ Sᗮ)), IsClosed L ∧ IsCompact L ∧
      IsClosed M ∧ IsCompact M ∧ orbitSumMap S T hST ⁻¹' C ⊆ L ×ˢ M := by
  have himage : IsCompact (Prod.snd '' C) := hC.image continuous_snd
  obtain ⟨L, M, hL, hL', hM, hM', hsub⟩ :=
    sumMap_proper S T hST (Prod.snd '' C) himage.isClosed himage
  refine ⟨Set.univ ×ˢ L, M, isClosed_univ.prod hL,
    isCompact_univ.prod hL', hM, hM', fun p hp => ?_⟩
  have hval : sumMap S T hST (p.1.2, p.2) ∈ Prod.snd '' C :=
    ⟨orbitSumMap S T hST p, hp, rfl⟩
  have hbox : (p.1.2, p.2) ∈ L ×ˢ M := hsub hval
  exact ⟨⟨trivial, hbox.1⟩, hbox.2⟩

/-- The structure map `(G₊ ∧ S^V) ∧ S^{W-V} → G₊ ∧ S^W`, induced by
`((t, x), a) ↦ (t, x + a)`. -/
def orbitStructureMap
    (S T : Submodule ℝ U)
    [FiniteDimensional ℝ T] (hST : S ≤ T) :
    C(OnePoint (G × ↥S) × OnePoint ↥(T ⊓ Sᗮ),
      OnePoint (G × ↥T)) where
  toFun := smashExt (orbitSumMap S T hST)
  continuous_toFun :=
    continuous_smashExt
      (continuous_orbitSumMap S T hST) (orbitSumMap_proper S T hST)

variable [Group G]
variable [DiscreteTopology G]
variable (𝒱 : GUniverse G U)

/-- The diagonal action of `g` on `G × V`, `(t, x) ↦ (g t, g x)`, as a homeomorphism. -/
def orbitActHomeo
    (S : 𝒱.indexingSet) (g : G) :
    (G × ↥S.1) ≃ₜ (G × ↥S.1) :=
  (Homeomorph.mulLeft g).prodCongr
    (actHomeo 𝒱 S g)

/-- The `G`-prespectrum `G₊ ∧ S`, whose value at `V` is `OnePoint (G × V)` with the diagonal
action of `G`, and whose structure maps are `i_{V,W}((t, x), a) = (t, x + a)`. -/
def orbitSphereGPrespectrum :
    GPrespectrum.{u, u, u} 𝒱 where
  space := fun S => OnePoint (G × ↥S.1)
  base := fun _ => ∞
  structureMap := fun S T hST =>
    have hfin := T.2.1
    orbitStructureMap S.1 T.1 hST
  structureMap_base := fun _ _ _ _ => rfl
  structureMap_infty := fun _ _ _ z => by
    cases z using OnePoint.rec <;> rfl
  structureMap_self := fun _ z => by
    cases z using OnePoint.rec with
    | infty => rfl
    | coe p =>
      refine congrArg OnePoint.some ?_
      exact Prod.ext rfl (Subtype.ext (add_zero (p.2 : U)))
  structureMap_trans := fun _ _ _ _ _ z b c => by
    cases z using OnePoint.rec with
    | infty => rfl
    | coe p =>
      refine congrArg OnePoint.some ?_
      exact Prod.ext rfl (Subtype.ext (add_assoc (p.2 : U) b c))
  act := fun S g =>
    (orbitActHomeo 𝒱 S g).onePointCongr
  continuous_act := fun S =>
    continuous_prod_of_discrete_left.2
      fun g => (orbitActHomeo 𝒱 S g).onePointCongr.continuous
  act_one := fun _ z => by
    cases z using OnePoint.rec with
    | infty => rfl
    | coe p =>
      have hone := DFunLike.congr_fun (map_one 𝒱.act) (p.2 : U)
      refine congrArg OnePoint.some ?_
      exact Prod.ext (one_mul p.1) (Subtype.ext hone)
  act_mul := fun _ g k z => by
    cases z using OnePoint.rec with
    | infty => rfl
    | coe p =>
      have hmul := DFunLike.congr_fun (map_mul 𝒱.act g k) (p.2 : U)
      refine congrArg OnePoint.some ?_
      exact Prod.ext (mul_assoc g k p.1) (Subtype.ext hmul)
  act_base := fun _ _ => rfl
  structureMap_act := fun _ _ _ g z b c hc => by
    cases z using OnePoint.rec with
    | infty => rfl
    | coe p =>
      have hval : 𝒱.act g p.2 + c = 𝒱.act g (p.2 + b) := by
        rw [map_add, hc]
      refine congrArg OnePoint.some ?_
      exact Prod.ext rfl (Subtype.ext hval)

/-- The map of `G`-prespectra `G₊ ∧ S → S` that forgets the orbit coordinate, `(t, x) ↦ x`. -/
def orbitFold :
    orbitSphereGPrespectrum 𝒱 ⟶
      sphereGPrespectrum 𝒱 :=
  ⟨⟨fun _ =>
        ⟨OnePoint.map Prod.snd,
          OnePoint.continuous_map
            continuous_snd
            tendsto_snd_coclosedCompact⟩,
      fun _ => rfl,
      fun _ _ _ z => by
        obtain ⟨a, b⟩ := z
        cases a using OnePoint.rec <;> cases b using OnePoint.rec <;> rfl⟩,
    fun _ _ z => by cases z using OnePoint.rec <;> rfl⟩

end Orbit

section Twisted

variable {G : Type w} [Group G]
variable [TopologicalSpace G] [DiscreteTopology G]
variable {U : Type u} [NormedAddCommGroup U]
variable [InnerProductSpace ℝ U] {U' : Type u}
variable [NormedAddCommGroup U'] [InnerProductSpace ℝ U']
variable (𝒱 : GUniverse G U)
variable (𝒱' : GUniverse G U')
variable (B : Type*) [TopologicalSpace B]
variable [MulAction G B] [ContinuousSMul G B]
variable (f : U →ₗᵢ[ℝ] U')

/-- The map `A → J(U, U')` with constant value `f`. -/
def constIso :
    C(B, LinearIsometrySpace U U') :=
  ContinuousMap.const B ⟨f⟩

variable {B f}

/-- Addition twisted by `f`: the map `V × (W - f V) → W`, `(x, a) ↦ f x + a`. -/
def twistSum
    (T : Submodule ℝ U') (S : Submodule ℝ U)
    (hST : S.map f.toLinearMap ≤ T) :
    ↥S × ↥(T ⊓ (S.map f.toLinearMap)ᗮ) → ↥T :=
  fun p => ⟨f p.1 + p.2,
    add_mem (hST (Submodule.mem_map_of_mem p.1.2)) p.2.2.1⟩

theorem continuous_twistSum
    (T : Submodule ℝ U') (S : Submodule ℝ U)
    (hST : S.map f.toLinearMap ≤ T) :
    Continuous (twistSum T S hST) := by
  have hleft : Continuous fun p : ↥S × ↥(T ⊓ (S.map f.toLinearMap)ᗮ) => f p.1 :=
    f.continuous.comp (continuous_subtype_val.comp continuous_fst)
  have hright : Continuous fun p : ↥S × ↥(T ⊓ (S.map f.toLinearMap)ᗮ) => (p.2 : U') :=
    continuous_subtype_val.comp continuous_snd
  exact (hleft.add hright).subtype_mk _

theorem norm_le_twistSum
    (T : Submodule ℝ U') (S : Submodule ℝ U)
    (hST : S.map f.toLinearMap ≤ T)
    (p : ↥S × ↥(T ⊓ (S.map f.toLinearMap)ᗮ)) :
    ‖p.1‖ ≤ ‖twistSum T S hST p‖ ∧
      ‖p.2‖ ≤ ‖twistSum T S hST p‖ := by
  have hperp : inner ℝ (f p.1) (p.2 : U') = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.mem_map_of_mem p.1.2) p.2.2.2
  obtain ⟨hfst, hsnd⟩ := norm_le_of_inner_eq_zero hperp
  rw [f.norm_map] at hfst
  exact ⟨hfst, hsnd⟩

theorem twistSum_proper
    (T : Submodule ℝ U') [FiniteDimensional ℝ T]
    (S : Submodule ℝ U) [FiniteDimensional ℝ S]
    (hST : S.map f.toLinearMap ≤ T)
    (C : Set ↥T) (_ : IsClosed C) (hC : IsCompact C) :
    ∃ (L : Set ↥S) (M : Set ↥(T ⊓ (S.map f.toLinearMap)ᗮ)),
      IsClosed L ∧ IsCompact L ∧ IsClosed M ∧ IsCompact M ∧
        twistSum T S hST ⁻¹' C ⊆ L ×ˢ M := by
  haveI hfinR : FiniteDimensional ℝ ↥(T ⊓ (S.map f.toLinearMap)ᗮ) :=
    Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨ρ, hρ⟩ := hC.isBounded.subset_closedBall 0
  refine ⟨Metric.closedBall 0 ρ, Metric.closedBall 0 ρ,
    Metric.isClosed_closedBall, isCompact_closedBall 0 ρ,
    Metric.isClosed_closedBall, isCompact_closedBall 0 ρ, fun p hp => ?_⟩
  have hnorm := hρ hp
  rw [mem_closedBall_zero_iff] at hnorm
  have hparts := norm_le_twistSum T S hST p
  exact ⟨mem_closedBall_zero_iff.2 (hparts.1.trans hnorm),
    mem_closedBall_zero_iff.2 (hparts.2.trans hnorm)⟩

/-- The map `k_{t,V,W} : S^V ∧ S^{W - f V} → S^W` induced by `(x, a) ↦ f x + a`. -/
def twistSphereMap
    (T : Submodule ℝ U') [FiniteDimensional ℝ T]
    (S : Submodule ℝ U) [FiniteDimensional ℝ S]
    (hST : S.map f.toLinearMap ≤ T) :
    C(OnePoint ↥S × OnePoint ↥(T ⊓ (S.map f.toLinearMap)ᗮ),
      OnePoint ↥T) where
  toFun := smashExt (twistSum T S hST)
  continuous_toFun :=
    continuous_smashExt
      (continuous_twistSum T S hST) (twistSum_proper T S hST)

variable (B f)

/-- The `G`-map `α ⋉ S_U → S_{U'}`, `k_t(x, a) = f x + a`, where `α` is constant at a `G`-linear
isometry `f : U → U'`. -/
def sphereTwistedHom
    (hj : ∀ g x, f (𝒱.act g x) = 𝒱'.act g (f x)) :
    GTwistedHom 𝒱 𝒱' (constIso B f)
      (sphereGPrespectrum 𝒱)
      (sphereGPrespectrum 𝒱') where
  map := fun _ S T hST =>
    have hfinT := T.2.1
    have hfinS := S.2.1
    twistSphereMap T.1 S.1 hST
  map_base := fun _ _ _ _ _ => rfl
  map_infty := fun _ _ _ _ z => by
    cases z using OnePoint.rec <;> rfl
  map_right := fun _ _ _ _ _ _ z a b c hc => by
    cases z using OnePoint.rec with
    | infty => rfl
    | coe y =>
      have hval : f y + a + b = f y + c := by
        rw [add_assoc, hc]
      refine congrArg OnePoint.some ?_
      exact Subtype.ext hval
  map_left := fun _ _ _ _ _ _ z c a b hb => by
    cases z using OnePoint.rec with
    | infty => rfl
    | coe y =>
      have hval : f (y + c) + a = f y + b := by
        rw [hb, map_add, add_assoc]
        rfl
      refine congrArg OnePoint.some ?_
      exact Subtype.ext hval
  map_act := fun g _ _ _ _ _ z a b hb => by
    cases z using OnePoint.rec with
    | infty => rfl
    | coe y =>
      have hval : f (𝒱.act g y) + b = 𝒱'.act g (f y + a) := by
        rw [hj, map_add, hb]
      refine congrArg OnePoint.some ?_
      exact Subtype.ext hval
  continuous_thom := fun C hC S T hCS => by
    have hfinT := T.2.1
    have hfinS := S.2.1
    let R := S.1.map f.toLinearMap
    -- the total space of the complements `W - f V` over the given compactum
    let E := {z : B × T.1 // z.1 ∈ C ∧
      (z.2 : U') ∈ (twistImage (constIso B f) z.1 S.1)ᗮ}
    let τ : E × S.1 → T.1 := fun z => ⟨f z.2 + z.1.1.2,
      add_mem
        (hCS _ z.1.2.1 (Submodule.mem_map_of_mem z.2.2))
        z.1.1.2.2⟩
    have hτ : Continuous τ :=
      ((f.continuous.comp
          (continuous_subtype_val.comp continuous_snd)).add
        (continuous_subtype_val.comp
          (continuous_snd.comp
            (continuous_subtype_val.comp
              continuous_fst)))).subtype_mk _
    refine (continuous_smashExt hτ fun D _ hD => ?_).congr ?_
    · obtain ⟨ρ, hρ⟩ := hD.isBounded.subset_closedBall 0
      -- the part of `E` of norm at most `ρ` is the trace of the compactum `F`
      let F : Set (B × T.1) :=
        C ×ˢ (Metric.closedBall (0 : T.1) ρ ∩ Subtype.val ⁻¹' (Rᗮ : Set U'))
      have hF : IsCompact F :=
        hC.prod ((isCompact_closedBall _ _).inter_right
          ((Submodule.isClosed_orthogonal R).preimage continuous_subtype_val))
      have hrange : F ⊆ Set.range (Subtype.val : E → B × T.1) :=
        fun y hy => ⟨⟨y, hy.1, hy.2.2⟩, rfl⟩
      have htrace : {z : E | ‖z.1.2‖ ≤ ρ} = Subtype.val ⁻¹' F := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, F,
          Set.mem_prod, Set.mem_inter_iff, mem_closedBall_zero_iff]
        exact ⟨fun hz => ⟨z.2.1, hz, z.2.2⟩, fun hz => hz.2.1⟩
      have hcompact : IsCompact {z : E | ‖z.1.2‖ ≤ ρ} := by
        rw [htrace]
        exact (IsInducing.subtypeVal.isCompact_preimage_iff hrange).2 hF
      have hclosed : IsClosed {z : E | ‖z.1.2‖ ≤ ρ} :=
        isClosed_le
          (continuous_norm.comp
            (continuous_snd.comp continuous_subtype_val))
          continuous_const
      refine ⟨{z : E | ‖z.1.2‖ ≤ ρ}, Metric.closedBall 0 ρ, hclosed, hcompact,
        Metric.isClosed_closedBall, isCompact_closedBall 0 ρ, ?_⟩
      rintro ⟨z, y⟩ hzy
      have hnorm := hρ hzy
      rw [mem_closedBall_zero_iff] at hnorm
      have hperp : inner ℝ (f y) (z.1.2 : U') = 0 :=
        Submodule.inner_right_of_mem_orthogonal
          (Submodule.mem_map_of_mem y.2) z.2.2
      obtain ⟨hfst, hsnd⟩ := norm_le_of_inner_eq_zero hperp
      rw [f.norm_map] at hfst
      exact ⟨hsnd.trans hnorm, mem_closedBall_zero_iff.2 (hfst.trans hnorm)⟩
    · rintro ⟨a, b⟩
      induction a using OnePoint.rec <;> induction b using OnePoint.rec <;> rfl

end Twisted

section Sign

variable {P : Type u}
variable [NormedAddCommGroup P]
  [InnerProductSpace ℝ P]

omit [NormedAddCommGroup P]
  [InnerProductSpace ℝ P] in
/-- A point of `P ⊕ P` is determined by its two coordinates. -/
theorem dbl_ext {a b : WithLp 2 (P × P)}
    (hfst : a.fst = b.fst) (hsnd : a.snd = b.snd) :
    a = b := by
  refine (WithLp.ext_iff 2).2 ?_
  exact Prod.ext hfst hsnd

/-- The reflection `σ` of `P ⊕ P` in its first summand, `σ(x, y) = (x, -y)`. -/
def flipSnd :
    WithLp 2 (P × P) ≃ₗᵢ[ℝ]
      WithLp 2 (P × P) where
  toFun a := WithLp.toLp 2 (a.fst, -a.snd)
  invFun a := WithLp.toLp 2 (a.fst, -a.snd)
  map_add' a b := dbl_ext rfl (neg_add _ _)
  map_smul' c a := dbl_ext rfl (smul_neg c _).symm
  left_inv a := dbl_ext rfl (neg_neg _)
  right_inv a := dbl_ext rfl (neg_neg _)
  norm_map' a := by simp [WithLp.prod_norm_eq_of_L2]

/-- `ℤˣ` acting on `P ⊕ P`, fixing the first summand and multiplying the second by the sign. -/
def signAct :
    ℤˣ →* (WithLp 2 (P × P) ≃ₗᵢ[ℝ]
      WithLp 2 (P × P)) where
  toFun a := if (a : ℤ) = 1 then 1 else flipSnd
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl
    all_goals
      rcases Int.units_eq_one_or b with rfl | rfl
      all_goals
        refine LinearIsometryEquiv.ext fun z => dbl_ext ?_ ?_
        all_goals simp [LinearIsometryEquiv.coe_mul, flipSnd]

theorem signAct_fst (a : ℤˣ)
    (z : WithLp 2 (P × P)) :
    (signAct a z).fst = z.fst := by
  rcases Int.units_eq_one_or a with rfl | rfl
  · simp [signAct]
  · simp [signAct, flipSnd]

theorem signAct_snd (a : ℤˣ)
    (z : WithLp 2 (P × P)) :
    (signAct a z).snd =
      ((a : ℤ) : ℝ) • z.snd := by
  rcases Int.units_eq_one_or a with rfl | rfl
  · simp [signAct]
  · simp [signAct, flipSnd]

/-- When a finite group acts, the translates of a finite-dimensional subspace add up to a
finite-dimensional invariant subspace containing it. -/
theorem exists_invariant_le_of_finite
    {K : Type*} [Group K] [Finite K]
    {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (r : K →* (X ≃ₗᵢ[ℝ] X))
    (S : Submodule ℝ X)
    (hS : FiniteDimensional ℝ S) :
    ∃ T : Submodule ℝ X, FiniteDimensional ℝ T ∧
      (∀ k, ∀ x ∈ T, r k x ∈ T) ∧ S ≤ T := by
  refine ⟨⨆ l, S.map (r l).toLinearEquiv.toLinearMap, inferInstance,
    fun k => ?_, fun x hx => ?_⟩
  · have hstable : (⨆ l, S.map (r l).toLinearEquiv.toLinearMap) ≤
        (⨆ l, S.map (r l).toLinearEquiv.toLinearMap).comap
          (r k).toLinearEquiv.toLinearMap := by
      refine iSup_le fun l => ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [Submodule.mem_comap]
      refine Submodule.mem_iSup_of_mem (k * l) ⟨x, hx, ?_⟩
      simp [LinearIsometryEquiv.coe_mul]
    exact fun x hx => hstable hx
  · refine Submodule.mem_iSup_of_mem 1 ⟨x, hx, ?_⟩
    simp

variable [IsUniverse P]

theorem isUniverse_dbl : IsUniverse (WithLp 2 (P × P)) := by
  refine ⟨?_⟩
  rw [(WithLp.linearEquiv 2 ℝ (P × P)).rank_eq, rank_prod', IsUniverse.rank_eq_aleph0,
    Cardinal.aleph0_add_aleph0]

/-- For a universe `P` and a nonzero vector `e` in it, the complete `ℤˣ`-universe `P ⊕ P^σ`: the
action is trivial on the first copy of `P` and by sign on the second. -/
def signUniverse (v : P) (hv : v ≠ 0) :
    GUniverse ℤˣ (WithLp 2 (P × P)) where
  act := signAct
  continuous_act := fun _ =>
    continuous_of_discreteTopology
  isUniverse := isUniverse_dbl
  exists_invariant_le := fun S hS =>
    exists_invariant_le_of_finite signAct S hS
  exists_fixed := by
    refine ⟨WithLp.toLp 2 (v, 0),
      fun hz => hv (congrArg WithLp.fst hz), fun a => ?_⟩
    refine dbl_ext (signAct_fst a _) ?_
    rw [signAct_snd]
    simp
  exists_copy A B hA hB _ := by
    -- embed the two coordinate projections of `A` separately, each away from that of `B`
    let A₁ := A.map (WithLp.fstₗ 2 ℝ P P)
    let A₂ := A.map (WithLp.sndₗ 2 ℝ P P)
    let B₁ := B.map (WithLp.fstₗ 2 ℝ P P)
    let B₂ := B.map (WithLp.sndₗ 2 ℝ P P)
    obtain ⟨k₁, hk₁⟩ := exists_isometry_orthogonal A₁ B₁
    obtain ⟨k₂, hk₂⟩ := exists_isometry_orthogonal A₂ B₂
    let pr₁ : A →ₗ[ℝ] A₁ :=
      (WithLp.fstₗ 2 ℝ P P).restrict fun z hz => Submodule.mem_map_of_mem hz
    let pr₂ : A →ₗ[ℝ] A₂ :=
      (WithLp.sndₗ 2 ℝ P P).restrict fun z hz => Submodule.mem_map_of_mem hz
    let Φ : A →ₗ[ℝ] WithLp 2 (P × P) :=
      (WithLp.linearEquiv 2 ℝ (P × P)).symm.toLinearMap ∘ₗ
        (k₁.toLinearMap ∘ₗ pr₁).prod (k₂.toLinearMap ∘ₗ pr₂)
    have hΦ₁ : ∀ x, (Φ x).fst = k₁ (pr₁ x) := fun _ => rfl
    have hΦ₂ : ∀ x, (Φ x).snd = k₂ (pr₂ x) := fun _ => rfl
    refine ⟨⟨Φ, fun x => ?_⟩, fun a x y hxy => dbl_ext ?_ ?_, fun x => ?_⟩
    · have hnorm : ‖Φ x‖ = ‖(x : WithLp 2 (P × P))‖ := by
        rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
        rw [hΦ₁, hΦ₂, k₁.norm_map, k₂.norm_map]
        rfl
      exact hnorm
    · have hco := (congrArg WithLp.fst hxy).trans (signAct_fst a _)
      have hpr : pr₁ y = pr₁ x := Subtype.ext hco
      change (Φ y).fst = (signAct a (Φ x)).fst
      rw [signAct_fst, hΦ₁, hΦ₁, hpr]
    · have hco := (congrArg WithLp.snd hxy).trans (signAct_snd a _)
      have hpr : pr₂ y = ((a : ℤ) : ℝ) • pr₂ x := Subtype.ext hco
      change (Φ y).snd = (signAct a (Φ x)).snd
      rw [signAct_snd, hΦ₂, hΦ₂, hpr, map_smul]
    · rw [Submodule.mem_orthogonal]
      intro z hz
      have hz₁ : inner ℝ z.fst (k₁ (pr₁ x)) = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem hz) (hk₁ _)
      have hz₂ : inner ℝ z.snd (k₂ (pr₂ x)) = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem hz) (hk₂ _)
      change inner ℝ z (Φ x) = 0
      rw [WithLp.prod_inner_apply]
      change inner ℝ z.fst (Φ x).fst + inner ℝ z.snd (Φ x).snd = 0
      rw [hΦ₁, hz₁, hΦ₂, hz₂, add_zero]

end Sign

section Models

/-- The vector `e₀` of the standard basis of `ℝ^∞`. -/
def basisZero : ↥realInfty :=
  ⟨lp.single 2 0 1,
    Submodule.subset_span (Set.mem_range_self 0)⟩

theorem basisZero_ne_zero : basisZero ≠ 0 := by
  intro hz
  exact orthonormal_single.ne_zero 0 (congrArg Subtype.val hz)

/-- `ℝ^∞ ⊕ (ℝ^∞)^σ` as a complete `ℤˣ`-universe: `-1` acts by `(x, y) ↦ (x, -y)`, so the trivial
and the sign representation each occur countably often. -/
def signRealUniverse :
    GUniverse ℤˣ
      (WithLp 2 (↥realInfty × ↥realInfty)) :=
  haveI := isUniverse_realInfty
  signUniverse
    basisZero basisZero_ne_zero

/-- The `ℤˣ`-universe `ℝ^∞ ⊕ (ℝ^∞)^σ` is complete. Given an orthogonal `ℤˣ`-representation `V`,
put `σ = ρ(-1)` and choose an isometry `e : V → ℝ^∞`; then
`v ↦ (e((v + σv)/2), e((v - σv)/2))` is equivariant, and isometric by the parallelogram law.
Catalogue: ht-def-g-universe. -/
theorem isComplete_signRealUniverse :
    signRealUniverse.IsComplete := by
  intro M _ _ _ r _
  have huniv := isUniverse_realInfty
  obtain ⟨i, -⟩ :=
    exists_isometry_orthogonal M (⊥ : Submodule ℝ realInfty)
  have hsq : r (-1) * r (-1) = 1 := by
    rw [← map_mul]
    simp
  have hinvol : ∀ x, r (-1) (r (-1) x) = x := fun x => DFunLike.congr_fun hsq x
  let Φ : M →ₗ[ℝ] WithLp 2 (↥realInfty × ↥realInfty) :=
    (WithLp.linearEquiv 2 ℝ
      (↥realInfty × ↥realInfty)).symm.toLinearMap ∘ₗ
      (i.toLinearMap ∘ₗ ((1 / 2 : ℝ) •
        (LinearMap.id + (r (-1)).toLinearEquiv.toLinearMap))).prod
      (i.toLinearMap ∘ₗ ((1 / 2 : ℝ) •
        (LinearMap.id - (r (-1)).toLinearEquiv.toLinearMap)))
  have heven : ∀ x, (Φ x).fst = i ((1 / 2 : ℝ) • (x + r (-1) x)) := fun _ => rfl
  have hodd : ∀ x, (Φ x).snd = i ((1 / 2 : ℝ) • (x - r (-1) x)) := fun _ => rfl
  refine ⟨⟨Φ, fun x => ?_⟩, fun a x => ?_⟩
  · have hquarter : ‖(1 / 2 : ℝ)‖ ^ 2 * (2 * (‖x‖ ^ 2 + ‖x‖ ^ 2)) = ‖x‖ ^ 2 := by
      rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring
    rw [WithLp.prod_norm_eq_of_L2, heven, hodd, i.norm_map, i.norm_map, norm_smul, norm_smul,
      mul_pow, mul_pow, ← mul_add, parallelogram_law_with_norm ℝ, (r (-1)).norm_map, hquarter]
    exact Real.sqrt_sq (norm_nonneg x)
  · change Φ (r a x) = signAct a (Φ x)
    rcases Int.units_eq_one_or a with rfl | rfl
    · rw [map_one, map_one]
      rfl
    · apply dbl_ext
      · rw [signAct_fst, heven, heven, hinvol, add_comm]
      · rw [signAct_snd, hodd, hodd, hinvol, ← map_smul]
        congr 1
        rw [smul_comm, ← neg_sub]
        simp

/-- The sphere `ℤˣ`-prespectrum of `ℝ^∞ ⊕ (ℝ^∞)^σ`: its value at an indexing space `V` is `S^V`,
on which `-1` acts by the reflection `(x, y) ↦ (x, -y)`. -/
def signSpherePrespectrum :
    GPrespectrum.{0, 0, 0} signRealUniverse := sphereGPrespectrum signRealUniverse

/-- `(ℤˣ)₊ ∧ S`, the orbit `ℤˣ`-prespectrum over `ℝ^∞ ⊕ (ℝ^∞)^σ`. -/
def signOrbitSpherePrespectrum :
    GPrespectrum.{0, 0, 0} signRealUniverse := orbitSphereGPrespectrum signRealUniverse

/-- Over `ℝ^∞ ⊕ (ℝ^∞)^σ`, the fold map `(ℤˣ)₊ ∧ S → S`; on `OnePoint (ℤˣ × V)` it is
`(t, x) ↦ x`. -/
def signFold :
    signOrbitSpherePrespectrum ⟶ signSpherePrespectrum := orbitFold signRealUniverse

/-- The `ℤˣ`-map `α ⋉ S → S`, `k_t(x, a) = x + a`, where `A = ℤˣ` is the free orbit and `α` is
constant at the identity of `U = ℝ^∞ ⊕ (ℝ^∞)^σ`. This is an instance of the source's case of `α`
constant at a `G`-linear isometry, where `α ⋉ E ≅ A₊ ∧ E`. -/
def signSphereTwistedHom :
    GTwistedHom
      signRealUniverse signRealUniverse
      (constIso ℤˣ
        (LinearIsometry.id : _ →ₗᵢ[ℝ]
          WithLp 2 (↥realInfty × ↥realInfty)))
      signSpherePrespectrum
      signSpherePrespectrum :=
  sphereTwistedHom
    signRealUniverse signRealUniverse
    ℤˣ LinearIsometry.id
    (fun _ _ => rfl)

/-- `signFold` regarded as a term of `GPrespectrum.Hom`: the maps
`OnePoint (ℤˣ × V) → OnePoint V`, `(t, x) ↦ x`, with the diagonal action of `ℤˣ` on `ℤˣ × V`. -/
def signFoldHom :
    GPrespectrum.Hom
      signOrbitSpherePrespectrum signSpherePrespectrum := signFold

end Models

section NotSpectrum

/-- The vector `(e₀, 0)` of `ℝ^∞ ⊕ (ℝ^∞)^σ`, which `ℤˣ` fixes. -/
def fixedVec :
    WithLp 2 (↥realInfty × ↥realInfty) :=
  WithLp.toLp 2 (basisZero, 0)

theorem fixedVec_ne_zero : fixedVec ≠ 0 := by
  intro hz
  exact basisZero_ne_zero (congrArg WithLp.fst hz)

/-- The zero subspace as an indexing space of `signRealUniverse`. -/
def botIdx :
    signRealUniverse.indexingSet :=
  ⟨⊥, inferInstance, fun a x hx =>
    (Submodule.mem_bot ℝ).2 (by rw [(Submodule.mem_bot ℝ).1 hx, map_zero])⟩

/-- Negation `a ↦ -a` as a homeomorphism from `W - 0` to `W`. -/
def negHomeo
    (S : Submodule ℝ (WithLp 2 (↥realInfty × ↥realInfty))) :
    ↥(S ⊓ (⊥ : Submodule ℝ
      (WithLp 2 (↥realInfty × ↥realInfty)))ᗮ) ≃ₜ ↥S where
  toFun a := ⟨-a, neg_mem a.2.1⟩
  invFun b := ⟨-b, neg_mem b.2, by simp⟩
  left_inv a := Subtype.ext (neg_neg (a : WithLp 2 (↥realInfty × ↥realInfty)))
  right_inv b := Subtype.ext (neg_neg (b : WithLp 2 (↥realInfty × ↥realInfty)))
  continuous_toFun :=
    continuous_subtype_val.neg.subtype_mk _
  continuous_invFun :=
    continuous_subtype_val.neg.subtype_mk _

/-- Over the nontrivial universe `ℝ^∞ ⊕ (ℝ^∞)^σ` the sphere `ℤˣ`-prespectrum fails to be a
`ℤˣ`-spectrum; in general a suspension `G`-prespectrum is no more than an inclusion prespectrum.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem signSpherePrespectrum_not_isSpectrum : ¬ GPrespectrum.IsSpectrum
    signSpherePrespectrum := by
  intro hspec
  obtain ⟨T, hT, hstable, hle⟩ := signRealUniverse.exists_invariant_le
    (ℝ ∙ fixedVec) inferInstance
  let t : signRealUniverse.indexingSet := ⟨T, hT, hstable⟩
  have hbot : botIdx.1 ≤ t.1 := bot_le
  have hperp : fixedVec ∈
      (⊥ : Submodule ℝ (WithLp 2 (↥realInfty × ↥realInfty)))ᗮ := by
    simp only [Submodule.bot_orthogonal_eq_top, Submodule.mem_top]
  let pt : ↥(t.1 ⊓ botIdx.1ᗮ) :=
    ⟨fixedVec, hle (Submodule.mem_span_singleton_self _), hperp⟩
  -- negation is a based map that no point of `S^0` is sent to
  let θ : ContinuousMap.BasedMap (∞ : OnePoint ↥(t.1 ⊓ botIdx.1ᗮ))
      (signSpherePrespectrum.base t) :=
    ⟨⟨(negHomeo T).onePointCongr,
      (negHomeo T).onePointCongr.continuous⟩, rfl⟩
  obtain ⟨z, hz⟩ := (hspec botIdx t hbot).bijective.2 θ
  have hpt := congrArg (fun k : ContinuousMap.BasedMap _ _ => k.1 (.some pt)) hz
  change signSpherePrespectrum.structureMap botIdx t hbot (z, .some pt) =
    (.some ⟨-fixedVec, neg_mem pt.2.1⟩ : OnePoint ↥T) at hpt
  induction z using OnePoint.rec with
  | infty => exact OnePoint.infty_ne_coe _ hpt
  | coe b =>
    have hb : (b : WithLp 2 (↥realInfty × ↥realInfty)) = 0 :=
      (Submodule.mem_bot ℝ).1 b.2
    have hsum := congrArg Subtype.val (OnePoint.coe_injective hpt)
    change (b : WithLp 2 (↥realInfty × ↥realInfty)) + fixedVec = -fixedVec at hsum
    rw [hb, zero_add] at hsum
    have hdouble : (2 : ℝ) • fixedVec = 0 :=
      (two_smul ℝ fixedVec).trans (eq_neg_iff_add_eq_zero.1 hsum)
    exact fixedVec_ne_zero ((smul_eq_zero.1 hdouble).resolve_left two_ne_zero)

end NotSpectrum

/-- `ℝ^∞` included as the sign summand of `ℝ^∞ ⊕ (ℝ^∞)^σ`, by `x ↦ (0, x)`. -/
def signSummandIso :
    ↥realInfty →ₗᵢ[ℝ]
      WithLp 2 (↥realInfty × ↥realInfty) where
  toLinearMap :=
    (WithLp.linearEquiv 2 ℝ
      (↥realInfty × ↥realInfty)).symm.toLinearMap ∘ₗ LinearMap.inr ℝ _ _
  norm_map' x := by
    simp only [WithLp.linearEquiv_symm_apply, WithLp.addEquiv_symm_apply,
      WithLp.norm_toLp_snd, Submodule.coe_norm,
      LinearMap.coe_comp, LinearMap.coe_inr, LinearEquiv.coe_coe,
      AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv_symm,
      Equiv.invFun_as_coe, Function.comp_apply]

theorem signSummandIso_apply (v : ↥realInfty) :
    signSummandIso v = WithLp.toLp 2 (0, v) := rfl

/-- The conjugation action `(g f)(u) = g f(g⁻¹ u)` on `J(ℝ^∞, ℝ^∞ ⊕ (ℝ^∞)^σ)` is not trivial. Here
`ℤˣ` acts trivially on the source, `-1` acts on the target by `(x, y) ↦ (x, -y)`, and conjugation
by `-1` turns the inclusion `x ↦ (0, x)` of the sign summand into `x ↦ (0, -x)`.
Catalogue: ht-def-conjugation-g-action-on-the-space-of-linear-isometries-u-u. -/
theorem conj_signSummand_apply
    (v : ↥realInfty) :
    ((trivialUniverse ℤˣ).conj signRealUniverse
      (-1) ⟨signSummandIso⟩).toLinearIsometry v = -signSummandIso v := by
  change signAct (-1) (signSummandIso v) = -signSummandIso v
  apply dbl_ext
  · rw [signAct_fst, signSummandIso_apply, WithLp.neg_fst, WithLp.toLp_fst, neg_zero]
  · rw [signAct_snd]
    simp only [WithLp.neg_snd, Units.val_neg, Units.val_one,
      Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_smul, one_smul]

/-- The `G`-set `J(U, U')` need not be trivial: for the conjugation action of `ℤˣ` on
`J(ℝ^∞, ℝ^∞ ⊕ (ℝ^∞)^σ)`, the inclusion of the sign summand is not fixed by `-1`.
Catalogue: ht-def-conjugation-g-action-on-the-space-of-linear-isometries-u-u. -/
theorem neg_one_smul_signSummand_ne : letI :=
      ((trivialUniverse ℤˣ).conjMulAction signRealUniverse)
    (-1 : ℤˣ) •
        (⟨signSummandIso⟩ :
          LinearIsometrySpace ↥realInfty (WithLp 2 (↥realInfty × ↥realInfty))) ≠
      ⟨signSummandIso⟩ := by
  intro hsame
  have heval := congrArg
    (fun i : LinearIsometrySpace ↥realInfty (WithLp 2 (↥realInfty × ↥realInfty)) =>
      i.toLinearIsometry basisZero) hsame
  have hneg : -signSummandIso basisZero = signSummandIso basisZero :=
    (conj_signSummand_apply basisZero).symm.trans heval
  have hdouble : (2 : ℝ) • signSummandIso basisZero = 0 :=
    (two_smul ℝ _).trans (eq_neg_iff_add_eq_zero.1 hneg.symm)
  have hzero : signSummandIso basisZero = 0 :=
    (smul_eq_zero.1 hdouble).resolve_left two_ne_zero
  exact basisZero_ne_zero
    (signSummandIso.injective (hzero.trans (map_zero signSummandIso).symm))

/-- Indexing spaces must be invariant, not merely finite-dimensional: in the `ℤˣ`-universe
`ℝ^∞ ⊕ (ℝ^∞)^σ` the line spanned by `(0, e₀)` is an indexing space, whereas the line spanned by
`(e₀, e₀)` is moved by `-1` and so is not one.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem indexingSet_signRealUniverse : (ℝ ∙ WithLp.toLp 2 ((0 : ↥realInfty), basisZero)) ∈
      signRealUniverse.indexingSet.carrier ∧
    (ℝ ∙ WithLp.toLp 2 (basisZero, basisZero)) ∉
      signRealUniverse.indexingSet.carrier := by
  refine ⟨?_, fun hline => ?_⟩
  · refine ⟨inferInstance, fun a z hz => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    refine Submodule.mem_span_singleton.2 ⟨((a : ℤ) : ℝ) * c, dbl_ext ?_ ?_⟩
    · change _ = (signAct a _).fst
      rw [signAct_fst]
      simp only [WithLp.toLp_fst, WithLp.smul_fst, smul_zero]
    · change _ = (signAct a _).snd
      rw [signAct_snd]
      simp only [WithLp.toLp_snd, WithLp.smul_snd, mul_smul]
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (hline.2 (-1) _ (Submodule.mem_span_singleton_self _))
    -- the first coordinate gives `c e₀ = e₀`, the second `c e₀ = -e₀`
    have h₁ := congrArg WithLp.fst hc
    change _ = (signAct (-1) _).fst at h₁
    rw [signAct_fst] at h₁
    simp only [WithLp.toLp_fst, WithLp.smul_fst] at h₁
    have h₂ := congrArg WithLp.snd hc
    change _ = (signAct (-1) _).snd at h₂
    rw [signAct_snd] at h₂
    simp only [WithLp.toLp_snd, WithLp.smul_snd, Units.val_neg, Units.val_one,
      Int.reduceNeg, Int.cast_neg, Int.cast_one, one_smul, neg_smul] at h₂
    have hopp : basisZero = -basisZero := h₁.symm.trans h₂
    have hdouble : (2 : ℝ) • basisZero = 0 :=
      (two_smul ℝ basisZero).trans (eq_neg_iff_add_eq_zero.1 hopp)
    exact basisZero_ne_zero ((smul_eq_zero.1 hdouble).resolve_left two_ne_zero)

/-- Spheres form a `ℤˣ`-prespectrum on `ℝ^∞ ⊕ (ℝ^∞)^σ` with the diagonal action: some
`ℤˣ`-prespectrum has `S^V` as its `V`-th space, with `ℤˣ` acting via `V`, and has structure maps
`(x, a) ↦ x + a`.  Both `x` and the suspension coordinate `a` are moved by the group, since
`(-1) x + (-1) a = (-1) (x + a)`.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem exists_gPrespectrum_sphere : ∃ (E : GPrespectrum.{0, 0, 0} signRealUniverse)
    (φ : ∀ S : signRealUniverse.indexingSet, E.space S ≃ₜ OnePoint ↥S.1),
    (∀ S c z, φ S (E.act S c z) = sphereAct signRealUniverse S c (φ S z)) ∧
      ∀ (S T : signRealUniverse.indexingSet) (hST : S.1 ≤ T.1) z b,
        φ T (E.structureMap S T hST (z, b)) =
          @sphereStructureMap _ _ _ S.1 T.1 T.2.1 hST (φ S z, b) := by
  refine ⟨signSpherePrespectrum, fun _ => Homeomorph.refl _,
    fun _ _ _ => ?_, fun _ _ _ _ _ => ?_⟩ <;> exact rfl

/-- Not every map of underlying prespectra is equivariant: on `ℝ^∞ ⊕ (ℝ^∞)^σ` the map
`S → (ℤˣ)₊ ∧ S`, `x ↦ (1, x)`, is a map of prespectra, but it does not commute with the actions
and hence comes from no map of `ℤˣ`-prespectra.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem exists_prespectrumHom_ne_gHom : ∃ k : signSpherePrespectrum.toPrespectrum ⟶
      signOrbitSpherePrespectrum.toPrespectrum,
    ∀ ψ : signSpherePrespectrum ⟶ signOrbitSpherePrespectrum, ψ.toHom ≠ k := by
  -- preimages of closed compact sets under `z ↦ (1, z)` lie in compact sets
  have hslice (S : signRealUniverse.indexingSet) :
      Filter.Tendsto (fun z : ↥S.1 => ((1 : ℤˣ), z))
        (Filter.coclosedCompact _) (Filter.coclosedCompact _) := by
    refine (Filter.hasBasis_coclosedCompact.tendsto_iff
      Filter.hasBasis_coclosedCompact).2 fun C hC => ?_
    have himage : IsCompact (Prod.snd '' C) := hC.2.image continuous_snd
    exact ⟨Prod.snd '' C, ⟨himage.isClosed, himage⟩, fun z hz hzC => hz ⟨_, hzC, rfl⟩⟩
  refine ⟨⟨fun S => ⟨OnePoint.map fun z => ((1 : ℤˣ), z), OnePoint.continuous_map
    (continuous_const.prodMk continuous_id) (hslice S)⟩, fun _ => rfl, ?_⟩, ?_⟩
  · rintro S T hST ⟨z, b⟩
    induction b using OnePoint.rec <;> induction z using OnePoint.rec <;> rfl
  · intro ψ hψ
    have hequiv := GPrespectrum.Hom.map_act ψ botIdx (-1) (.some 0)
    rw [hψ] at hequiv
    change (.some ((1 : ℤˣ), _) : OnePoint (ℤˣ × ↥botIdx.1)) =
      OnePoint.some ((-1 : ℤˣ) * 1, _) at hequiv
    have hcoord := congrArg Prod.fst (OnePoint.coe_injective hequiv)
    have hunit : (1 : ℤˣ) = -1 * 1 := hcoord
    exact absurd hunit (by decide)

/-- The components of a `ℤˣ`-map `α ⋉ S → S` cannot be chosen independently, where `A = ℤˣ` and `α`
is constant at `id` on `ℝ^∞ ⊕ (ℝ^∞)^σ`: since `k_{gt}(g x, g a) = g k_t(x, a)`, the component `k_1`
determines `k_{-1}`, so `k_1(x, a) = x + a` excludes `k_{-1}` being constant at the basepoint.
Catalogue: ht-con-equivariant-twisted-half-smash-product. -/
theorem not_exists_twistedHom_const_neg_one : ¬ ∃ κ : GTwistedHom
      signRealUniverse signRealUniverse
      (constIso ℤˣ (LinearIsometry.id :
        _ →ₗᵢ[ℝ] WithLp 2 (↥realInfty × ↥realInfty)))
      signSpherePrespectrum
      signSpherePrespectrum,
    (∀ S T hST q, κ.map 1 S T hST q = signSphereTwistedHom.map 1 S T hST q) ∧
      ∀ S T hST q, κ.map (-1) S T hST q = ∞ := by
  rintro ⟨κ, hone, hminus⟩
  have hbase : ∀ s, s = (-1 : ℤˣ) → ∀ S T hST q, κ.map s S T hST q = ∞ := by
    rintro _ rfl
    exact hminus
  have horbit : ((-1 : ℤˣ) • (1 : ℤˣ)) = -1 := by decide
  have hzero (s : ℤˣ) :
      twistImage (constIso ℤˣ (LinearIsometry.id :
        _ →ₗᵢ[ℝ] WithLp 2 (↥realInfty × ↥realInfty))) s botIdx.1 ≤ botIdx.1 :=
    (Submodule.map_bot _).le
  have hequiv := κ.map_act (-1) 1 botIdx botIdx (hzero 1) (hzero _) (.some 0) 0 0
    (by
      rw [ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
      rw [map_zero])
  rw [hbase _ horbit, hone] at hequiv
  exact OnePoint.infty_ne_coe _ hequiv

/-- For an object of `G𝒮(U'; U)` and `V ⊆ W`, triviality passes from `E_W` down to `E_V`: when all
spaces of `E_W` are points, so are those of `E_V`, because a map out of `E_V` is determined by
composing it with `ρ_{V,W}`.
Catalogue: ht-con-equivariant-category-g-u-u. -/
theorem spectrumFamily_subsingleton_of_le
    {H : Type w} [Group H] [TopologicalSpace H]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {A' : Type u'} [NormedAddCommGroup A'] [InnerProductSpace ℝ A']
    {𝒜 : GUniverse H A} {𝒜' : GUniverse H A'}
    (fam : GSpectrumFamily.{w, u, u', v} 𝒜 𝒜') (S T : 𝒜.indexingSet) (hST : S.1 ≤ T.1)
    (hT : ∀ Y, Subsingleton ((fam.spectrum T).obj.space Y)) (Y : 𝒜'.indexingSet) :
    Subsingleton ((fam.spectrum S).obj.space Y) := by
  -- after composing with `ρ`, the identity and the constant map become equal
  have hconst := hom_ext_rho fam S T hST
    ⟨(fam.spectrum S).obj.toPrespectrum, (fam.spectrum S).2⟩
    (𝟙 _) (Prespectrum.constHom _ _) fun R => ContinuousMap.ext fun q => by
      obtain ⟨z, b⟩ := q
      rw [@Subsingleton.elim _ (hT R) z ((fam.spectrum T).obj.base R)]
      change (fam.rho S T hST).map R (_, b) = (fam.spectrum S).obj.base R
      exact (fam.rho S T hST).map_base_left R b
  have hpoint (z : (fam.spectrum S).obj.space Y) := congrArg (fun k => k.map Y z) hconst
  exact ⟨fun z₁ z₂ => (hpoint z₁).trans (hpoint z₂).symm⟩

/-- The twisted function spectrum into a point is a point: for any `G`-map `α : A → J(U, U')`, all
spaces of `F[α, *)` are one-point spaces, `*` being the one-point `G`-spectrum.
Catalogue: ht-con-equivariant-twisted-function-spectrum. -/
theorem twistedFunction_point_subsingleton
    {H : Type w} [Group H] [TopologicalSpace H]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {A' : Type u'} [NormedAddCommGroup A'] [InnerProductSpace ℝ A']
    {𝒜 : GUniverse H A} {𝒜' : GUniverse H A'}
    {P : Type*} [TopologicalSpace P] [MulAction H P] [ContinuousSMul H P]
    (γ : C(P, LinearIsometrySpace A A')) (hγ : ∀ a s, γ (a • s) = 𝒜.conj 𝒜' a (γ s))
    (Φ : GTwistedFunction 𝒜 𝒜' γ hγ (pointGSpectrum.{w, u', v} 𝒜'))
    (S : 𝒜.indexingSet) : Subsingleton (Φ.spectrum.obj.space S) := by
  obtain ⟨_, -, hunique⟩ := Φ.universal Φ.spectrum Φ.counit
  -- two endomorphisms classify the counit: the identity, and the one factoring through the point
  have h₁ := hunique (𝟙 _) fun _ _ _ _ _ => rfl
  have h₂ := hunique (toPointGHom Φ.spectrum ≫ fromPointGHom Φ.spectrum)
    fun _ _ _ _ _ => rfl
  have hconst := h₁.trans h₂.symm
  have hpoint (z : Φ.spectrum.obj.space S) :=
    congrArg (fun k => k.hom.toHom.map S z) hconst
  exact ⟨fun z₁ z₂ => (hpoint z₁).trans (hpoint z₂).symm⟩

section IndexingSpaces

/-- In any `G`-universe, `0` is an indexing space.
Catalogue: ht-def-indexing-space-in-a-g-universe. -/
theorem bot_mem_indexingSet
    (𝒜 : GUniverse G U) : (⊥ : Submodule ℝ U) ∈ 𝒜.indexingSet.carrier := by
  refine ⟨inferInstance, fun a z hz => ?_⟩
  rw [(Submodule.mem_bot ℝ).1 hz, map_zero]
  exact zero_mem _

/-- Indexing spaces are closed under sums `S + T`.
Catalogue: ht-def-indexing-space-in-a-g-universe. -/
theorem sup_mem_indexingSet (𝒜 : GUniverse G U) {S T : Submodule ℝ U}
    (hS : S ∈ 𝒜.indexingSet.carrier) (hT : T ∈ 𝒜.indexingSet.carrier) :
    S ⊔ T ∈ 𝒜.indexingSet.carrier := by
  haveI : FiniteDimensional ℝ S := hS.1
  haveI : FiniteDimensional ℝ T := hT.1
  refine ⟨inferInstance, fun a z hz => ?_⟩
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 hz
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · exact hS.2 a s hs
  · exact hT.2 a t ht

/-- Indexing spaces are closed under complements: if `S` and `T` are indexing spaces then so is
`T - S = T ⊓ Sᗮ`, since the isometric action of `G` preserves `Sᗮ` along with `S`.
Catalogue: ht-def-indexing-space-in-a-g-universe. -/
theorem inf_orthogonal_mem_indexingSet (𝒜 : GUniverse G U) {S T : Submodule ℝ U}
    (hS : S ∈ 𝒜.indexingSet.carrier) (hT : T ∈ 𝒜.indexingSet.carrier) :
    T ⊓ Sᗮ ∈ 𝒜.indexingSet.carrier := by
  haveI : FiniteDimensional ℝ T := hT.1
  refine ⟨Submodule.finiteDimensional_inf_left T Sᗮ, fun a z hz => ?_⟩
  refine ⟨hT.2 a z hz.1, (Submodule.mem_orthogonal S _).2 fun s hs => ?_⟩
  have hcancel : 𝒜.act a (𝒜.act a⁻¹ s) = s := by
    rw [map_inv]
    exact (𝒜.act a).apply_symm_apply s
  calc inner ℝ s (𝒜.act a z)
    _ = inner ℝ (𝒜.act a (𝒜.act a⁻¹ s)) (𝒜.act a z) := by rw [hcancel]
    _ = inner ℝ (𝒜.act a⁻¹ s) z := (𝒜.act a).inner_map_map _ _
    _ = 0 := Submodule.inner_right_of_mem_orthogonal (hS.2 a⁻¹ s hs) hz.2

/-- If `S ⊆ T` with `S` an indexing space, then `T` is the sum of `S` and `T - S`.
Catalogue: ht-def-indexing-space-in-a-g-universe. -/
theorem sup_inf_orthogonal_eq (𝒜 : GUniverse G U) {S T : Submodule ℝ U}
    (hS : S ∈ 𝒜.indexingSet.carrier) (hST : S ≤ T) : S ⊔ T ⊓ Sᗮ = T := by
  haveI : FiniteDimensional ℝ S := hS.1
  rw [inf_comm]
  exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hST

/-- An indexing space `S` as an orthogonal representation of `G`: the action on `U` restricts to an
action on `S` by linear isometries. -/
def indexingRep (𝒜 : GUniverse G U) (S : 𝒜.indexingSet) :
    G →* (↥S.1 ≃ₗᵢ[ℝ] ↥S.1) where
  toFun a :=
    { toFun := fun s => ⟨𝒜.act a s, S.2.2 a s s.2⟩
      invFun := fun s => ⟨𝒜.act a⁻¹ s, S.2.2 a⁻¹ s s.2⟩
      map_add' := fun s t => Subtype.ext (map_add (𝒜.act a) (s : U) t)
      map_smul' := fun c s => Subtype.ext (map_smul (𝒜.act a) c (s : U))
      left_inv := fun s => Subtype.ext (by
        simp only [LinearIsometryEquiv.coe_inv, map_inv,
          LinearIsometryEquiv.symm_apply_apply])
      right_inv := fun s => Subtype.ext (by
        simp only [LinearIsometryEquiv.coe_inv, map_inv,
          LinearIsometryEquiv.apply_symm_apply])
      norm_map' := fun s => (𝒜.act a).norm_map (s : U) }
  map_one' := LinearIsometryEquiv.ext fun s => Subtype.ext (by
    change 𝒜.act 1 (s : U) = s
    rw [map_one]
    rfl)
  map_mul' a b := LinearIsometryEquiv.ext fun s => Subtype.ext (by
    change 𝒜.act (a * b) (s : U) = 𝒜.act a (𝒜.act b (s : U))
    rw [map_mul]
    rfl)

/-- On vectors of `S`, the representation `indexingRep` is computed by the action on `U`.
Catalogue: ht-def-indexing-space-in-a-g-universe. -/
theorem coe_indexingRep (𝒜 : GUniverse G U) (S : 𝒜.indexingSet) (a : G) (s : ↥S.1) :
    ((indexingRep 𝒜 S a s : ↥S.1) : U) = 𝒜.act a s := by
  exact rfl

end IndexingSpaces

section Adjoint

variable {𝒜 : GUniverse G U}

/-- Equivariance of the adjoint structure map `σ̃ : E_S → Ω^{T-S} E_T`, where `G` acts on the loop
space by conjugation: `σ̃(a z)(b) = a (σ̃(z)(a⁻¹ b))`.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem adjointStructureMap_act (E : GPrespectrum.{w, u, v} 𝒜) (S T : 𝒜.indexingSet)
    (hST : S.1 ≤ T.1) (a : G) (z : E.space S) (b : ↥(T.1 ⊓ S.1ᗮ)) :
    (E.adjointStructureMap S T hST (E.act S a z)).1 (OnePoint.some b) =
      E.act T a ((E.adjointStructureMap S T hST z).1
        (OnePoint.some ⟨𝒜.act a⁻¹ b,
          (inf_orthogonal_mem_indexingSet 𝒜 S.2 T.2).2 a⁻¹ b b.2⟩)) := by
  refine E.structureMap_act S T hST a z _ b ?_
  simp only [LinearIsometryEquiv.coe_inv, map_inv,
    LinearIsometryEquiv.apply_symm_apply]

/-- Transitivity of the adjoint structure maps: given `S ⊆ T ⊆ R`, the identification
`Ω^{T-S} Ω^{R-T} E_R ≅ Ω^{R-S} E_R` turns the iterated map into the direct one, that is
`σ̃_{T,R}(σ̃_{S,T}(z)(b))(c) = σ̃_{S,R}(z)(b + c)`.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem adjointStructureMap_trans (E : GPrespectrum.{w, u, v} 𝒜) (S T R : 𝒜.indexingSet)
    (hST : S.1 ≤ T.1) (hTR : T.1 ≤ R.1) (z : E.space S)
    (b : ↥(T.1 ⊓ S.1ᗮ)) (c : ↥(R.1 ⊓ T.1ᗮ)) :
    (E.adjointStructureMap T R hTR
        ((E.adjointStructureMap S T hST z).1 (OnePoint.some b))).1 (OnePoint.some c) =
      (E.adjointStructureMap S R (hST.trans hTR) z).1 (OnePoint.some ⟨b + c,
        add_mem (hTR b.2.1) c.2.1, add_mem b.2.2 (Submodule.orthogonal_le hST c.2.2)⟩) := by
  exact E.structureMap_trans S T R hST hTR z b c

/-- Naturality of the adjoint structure maps: every map `k` of `G`-prespectra satisfies
`σ̃'(k_S z) = Ω^{T-S}(k_T)(σ̃ z)`.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem adjointStructureMap_hom {E F : GPrespectrum.{w, u, v} 𝒜} (k : E ⟶ F)
    (S T : 𝒜.indexingSet) (hST : S.1 ≤ T.1) (z : E.space S)
    (b : OnePoint ↥(T.1 ⊓ S.1ᗮ)) :
    (F.adjointStructureMap S T hST (k.toHom.map S z)).1 b =
      k.toHom.map T ((E.adjointStructureMap S T hST z).1 b) := by
  exact (k.toHom.map_structureMap S T hST (z, b)).symm

end Adjoint

section FunctionSpectrum

variable (𝒰 : GUniverse G U)

/-- `G` preserves the orthogonal complement of every indexing space. -/
theorem act_mem_orthogonal (S : 𝒰.indexingSet) (a : G) {z : U} (hz : z ∈ S.1ᗮ) :
    𝒰.act a z ∈ S.1ᗮ := by
  refine (Submodule.mem_orthogonal S.1 _).2 fun s hs => ?_
  have hcancel : 𝒰.act a (𝒰.act a⁻¹ s) = s := by
    rw [map_inv]
    exact (𝒰.act a).apply_symm_apply s
  calc inner ℝ s (𝒰.act a z)
    _ = inner ℝ (𝒰.act a (𝒰.act a⁻¹ s)) (𝒰.act a z) := by rw [hcancel]
    _ = inner ℝ (𝒰.act a⁻¹ s) z := (𝒰.act a).inner_map_map _ _
    _ = 0 := Submodule.inner_right_of_mem_orthogonal (S.2.2 a⁻¹ s hs) hz

/-- The translation maps. A function `k` on `Sᗮ` and a vector `b ∈ T - S` give the function
`σ_{S,T}(k, b) = k(b + ·)` on `Tᗮ`, while `σ_{S,T}(k, ∞)` is constantly `false`. -/
def translate (S T : 𝒰.indexingSet) (hST : S.1 ≤ T.1)
    (r : (↥S.1ᗮ → Bool) × OnePoint ↥(T.1 ⊓ S.1ᗮ)) : ↥T.1ᗮ → Bool :=
  fun c => r.2.elim false fun b =>
    r.1 ⟨(b : U) + c, add_mem b.2.2 (Submodule.orthogonal_le hST c.2)⟩

/-- `G` acts on the functions on `Sᗮ` by `(a k)(c) = k(a⁻¹ c)`. -/
def conjFun (S : 𝒰.indexingSet) (a : G) (k : ↥S.1ᗮ → Bool) : ↥S.1ᗮ → Bool :=
  fun c => k ⟨𝒰.act a⁻¹ c, act_mem_orthogonal 𝒰 S a⁻¹ c.2⟩

/-- A function on `Sᗮ` is determined by its translates `k(b + ·)` to `Tᗮ`, `b ∈ T - S`, because
each vector of `Sᗮ` has the form `b + c` with `b ∈ T - S` and `c ∈ Tᗮ`. -/
theorem translate_injective (S T : 𝒰.indexingSet) (hST : S.1 ≤ T.1) {k l : ↥S.1ᗮ → Bool}
    (htr : ∀ b : ↥(T.1 ⊓ S.1ᗮ),
      translate 𝒰 S T hST (k, .some b) = translate 𝒰 S T hST (l, .some b)) :
    k = l := by
  haveI hfin : FiniteDimensional ℝ T.1 := T.2.1
  funext v
  obtain ⟨b, hbT, c, hc, hv⟩ := Submodule.exists_add_mem_mem_orthogonal (K := T.1) (v : U)
  have hcS : c ∈ S.1ᗮ := Submodule.orthogonal_le hST hc
  have hbS : b ∈ S.1ᗮ := by
    have hdiff : (v : U) - c ∈ S.1ᗮ := sub_mem v.2 hcS
    rwa [hv, add_sub_cancel_right] at hdiff
  have hsplit : v = ⟨b + c, add_mem hbS hcS⟩ := Subtype.ext hv
  have hval := congrFun (htr ⟨b, hbT, hbS⟩) ⟨c, hc⟩
  exact (congrArg k hsplit).trans (hval.trans (congrArg l hsplit.symm))

/-- Any family of functions on `Tᗮ` with index set `T - S` consists of the translates of a single
function on `Sᗮ`, since a vector is a sum `b + c`, `b ∈ T`, `c ∈ Tᗮ`, in only one way. -/
theorem exists_translate_eq (S T : 𝒰.indexingSet) (hST : S.1 ≤ T.1)
    (K : ↥(T.1 ⊓ S.1ᗮ) → ↥T.1ᗮ → Bool) :
    ∃ k : ↥S.1ᗮ → Bool, ∀ b, translate 𝒰 S T hST (k, .some b) = K b := by
  let m : ↥(T.1 ⊓ S.1ᗮ) × ↥T.1ᗮ → ↥S.1ᗮ := fun r =>
    ⟨(r.1 : U) + r.2, add_mem r.1.2.2 (Submodule.orthogonal_le hST r.2.2)⟩
  -- addition is injective, so a function can be extended along it
  have hm : Function.Injective m := by
    rintro ⟨b, c⟩ ⟨b', c'⟩ hr
    have hsum : (b : U) + c = b' + c' := congrArg Subtype.val hr
    have hdiff : (b : U) - b' = c' - c :=
      sub_eq_sub_iff_add_eq_add.2 (hsum.trans (add_comm _ _))
    have hperp : (b : U) - b' ∈ T.1ᗮ := by
      rw [hdiff]
      exact sub_mem c'.2 c.2
    have hboth : (b : U) - b' ∈ T.1 ⊓ T.1ᗮ :=
      Submodule.mem_inf.2 ⟨sub_mem b.2.1 b'.2.1, hperp⟩
    have hb : (b : U) = b' := by
      rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hboth
    rw [hb] at hsum
    exact Prod.ext (Subtype.ext hb) (Subtype.ext (add_left_cancel hsum))
  obtain ⟨k, hk⟩ : ∃ k : ↥S.1ᗮ → Bool, ∀ r, k (m r) = K r.1 r.2 :=
    ⟨Function.extend m (fun r => K r.1 r.2) fun _ => false,
      fun r => hm.extend_apply _ _ r⟩
  exact ⟨k, fun b => funext fun c => hk (b, c)⟩

/-- The `G`-prespectrum whose level `E_S` consists of all functions `Sᗮ → Bool`, made into an
indiscrete space with the constant function `false` as basepoint. Its structure maps are the
translations `σ_{S,T}(k, b) = k(b + ·)`, and `G` acts by `(a k)(c) = k(a⁻¹ c)`. -/
def boolFunGPrespectrum :
    GPrespectrum.{w, u, u} 𝒰 where
  space S := ↥S.1ᗮ → Bool
  topologicalSpace _ := ⊤
  base _ := fun _ => false
  structureMap S T hST := @ContinuousMap.mk _ _
    (@instTopologicalSpaceProd _ _ ⊤ _) ⊤ (translate 𝒰 S T hST) continuous_top
  structureMap_base _ _ _ q := by
    induction q using OnePoint.rec <;> rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self S k := funext fun z => congrArg k (Subtype.ext (zero_add (z : U)))
  structureMap_trans _ _ _ _ _ k b c :=
    funext fun z => congrArg k (Subtype.ext (add_assoc (b : U) c z).symm)
  act S a k := conjFun 𝒰 S a k
  continuous_act _ := continuous_top
  act_one S k := funext fun z => congrArg k (Subtype.ext (by
    change 𝒰.act 1⁻¹ (z : U) = z
    rw [inv_one, map_one]
    rfl))
  act_mul S a a' k := funext fun z => congrArg k (Subtype.ext (by
    change 𝒰.act (a * a')⁻¹ (z : U) = 𝒰.act a'⁻¹ (𝒰.act a⁻¹ z)
    rw [mul_inv_rev, map_mul]
    rfl))
  act_base _ _ := rfl
  structureMap_act S T hST a k b c hc := funext fun z => congrArg k (Subtype.ext (by
    change 𝒰.act a⁻¹ ((c : U) + z) = b + 𝒰.act a⁻¹ z
    rw [map_add, hc]
    rw [map_inv, LinearIsometryEquiv.coe_inv]
    rw [LinearIsometryEquiv.symm_apply_apply]))

/-- The adjoint structure maps of `boolFunGPrespectrum` are bijections. -/
theorem bijective_adjoint_boolFun (S T : 𝒰.indexingSet) (hST : S.1 ≤ T.1) :
    Function.Bijective ((boolFunGPrespectrum 𝒰).adjointStructureMap S T hST) := by
  refine ⟨fun k l hkl => translate_injective 𝒰 S T hST fun b => ?_, fun θ => ?_⟩
  · exact congrArg (fun θ : ContinuousMap.BasedMap
      (∞ : OnePoint ↥(T.1 ⊓ S.1ᗮ)) ((boolFunGPrespectrum 𝒰).base T) => θ.1 (OnePoint.some b)) hkl
  · obtain ⟨k, hk⟩ := exists_translate_eq 𝒰 S T hST fun b => θ.1 (OnePoint.some b)
    refine ⟨k, Subtype.ext (ContinuousMap.ext fun q => ?_)⟩
    induction q using OnePoint.rec with
    | infty => exact θ.2.symm
    | coe b => exact hk b

/-- `boolFunGPrespectrum 𝒰` is a `G`-spectrum, because the adjoint structure map
`σ̃ : E_S → Ω^{T-S} E_T` is a bijection between indiscrete spaces.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem isSpectrum_boolFunGPrespectrum :
    GPrespectrum.IsSpectrum (boolFunGPrespectrum 𝒰) := by
  intro S T hST
  have hbij := bijective_adjoint_boolFun 𝒰 S T hST
  have hcurry :=
    (ContinuousMap.curry ((boolFunGPrespectrum 𝒰).structureMap S T hST)).continuous
  refine ⟨hcurry.subtype_mk _, fun O hO => ?_, hbij⟩
  obtain rfl | rfl := (TopologicalSpace.isOpen_top_iff O).1 (by exact hO)
  · rw [Set.image_empty]
    exact isOpen_empty
  · rw [Set.image_univ, hbij.2.range_eq]
    exact isOpen_univ

/-- `boolFunGPrespectrum 𝒰` as an object of the category of `G`-spectra. -/
def boolFunGSpectrum :
    GSpectrum.{w, u, u} 𝒰 := ⟨boolFunGPrespectrum 𝒰,
  isSpectrum_boolFunGPrespectrum 𝒰⟩

/-- Every level of the function spectrum has a point besides the basepoint, namely the constant
function `true`.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem boolFunGSpectrum_ne_base (S : 𝒰.indexingSet) :
    ∃ z : (boolFunGSpectrum 𝒰).obj.space S, z ≠ (boolFunGSpectrum 𝒰).obj.base S := by
  refine ⟨fun _ => true, fun hk => ?_⟩
  have hval := congrFun hk (0 : ↥S.1ᗮ)
  exact (by decide : false ≠ true) hval.symm

/-- If `G` acts nontrivially on the universe, then it acts nontrivially on the function spectrum:
when `a z ≠ z`, the indicator function of `z`, a point of level `0`, is moved by `a`.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem exists_act_boolFunGSpectrum_ne (hact : ¬ 𝒰.IsTrivial) :
    ∃ (a : G) (k : (boolFunGSpectrum 𝒰).obj.space ⟨⊥, bot_mem_indexingSet 𝒰⟩),
      (boolFunGSpectrum 𝒰).obj.act _ a k ≠ k := by
  classical
  obtain ⟨a, ha⟩ := not_forall.1 hact
  obtain ⟨z, hz⟩ := not_forall.1 ha
  have hcancel : 𝒰.act a⁻¹ (𝒰.act a z) = z := by
    rw [map_inv]
    exact (𝒰.act a).symm_apply_apply z
  have hperp : 𝒰.act a z ∈ (⊥ : Submodule ℝ U)ᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun s hs => ?_
    rw [(Submodule.mem_bot ℝ).1 hs, inner_zero_left]
  refine ⟨a, fun c => decide ((c : U) = z), fun hfix => hz ?_⟩
  have hval := congrFun hfix ⟨𝒰.act a z, hperp⟩
  change decide (𝒰.act a⁻¹ (𝒰.act a z) = z) = decide (𝒰.act a z = z) at hval
  exact of_decide_eq_true (hval.symm.trans (decide_eq_true hcancel))

/-- A copy of the set of functions `Sᗮ → Bool`, which will get a topology other than the
indiscrete one. -/
def OriginLevel (S : 𝒰.indexingSet) : Type u := ↥S.1ᗮ → Bool

open Classical in
/-- For `S = 0` this evaluates a function on `Sᗮ` at `0`; for all other `S` it is `false`. -/
def originValue (S : 𝒰.indexingSet) (k : OriginLevel 𝒰 S) : Bool :=
  if S.1 = ⊥ then (k : ↥S.1ᗮ → Bool) 0 else false

/-- `OriginLevel` has the topology induced by `originValue` from `Bool`. At `S = 0` this makes
`{k | k 0 = true}` an open set, and at `S ≠ 0` it is the indiscrete topology. -/
instance (S : 𝒰.indexingSet) : TopologicalSpace (OriginLevel 𝒰 S) :=
  TopologicalSpace.induced (originValue 𝒰 S) inferInstance

/-- The map `translate`, read on the levels `OriginLevel`. -/
def originTranslate (S T : 𝒰.indexingSet) (hST : S.1 ≤ T.1)
    (r : OriginLevel 𝒰 S × OnePoint ↥(T.1 ⊓ S.1ᗮ)) : OriginLevel 𝒰 T :=
  translate 𝒰 S T hST r

/-- The map `conjFun`, read on the level `OriginLevel`. -/
def originConj (S : 𝒰.indexingSet) (a : G) (k : OriginLevel 𝒰 S) : OriginLevel 𝒰 S :=
  conjFun 𝒰 S a k

/-- The translation maps remain continuous when the levels carry the topology of `OriginLevel`. -/
theorem continuous_originTranslate (S T : 𝒰.indexingSet) (hST : S.1 ≤ T.1) :
    Continuous (originTranslate 𝒰 S T hST) := by
  refine continuous_induced_rng.2 ?_
  by_cases hT : T.1 = ⊥
  · have hS : S.1 = ⊥ := le_bot_iff.1 (hST.trans hT.le)
    have hzero (b : ↥(T.1 ⊓ S.1ᗮ)) : (b : U) = 0 :=
      (Submodule.mem_bot ℝ).1 (hT.le b.2.1)
    haveI hsub : Subsingleton ↥(T.1 ⊓ S.1ᗮ) :=
      ⟨fun b c => Subtype.ext ((hzero b).trans (hzero c).symm)⟩
    haveI hfin : Finite (OnePoint ↥(T.1 ⊓ S.1ᗮ)) :=
      inferInstanceAs (Finite (Option ↥(T.1 ⊓ S.1ᗮ)))
    have hformula : originValue 𝒰 T ∘ originTranslate 𝒰 S T hST =
        fun r => (r.2.elim false fun _ => true) && originValue 𝒰 S r.1 := by
      funext r
      obtain ⟨k, q⟩ := r
      induction q using OnePoint.rec with
      | infty => exact if_pos hT
      | coe b =>
        refine (if_pos hT).trans (Eq.trans ?_ (if_pos hS).symm)
        exact congrArg k (Subtype.ext (by
          show (b : U) + ((0 : ↥T.1ᗮ) : U) = ((0 : ↥S.1ᗮ) : U)
          rw [hzero b, Submodule.coe_zero, Submodule.coe_zero, add_zero]))
    -- each ingredient of the formula is continuous
    have hand : Continuous fun x : Bool × Bool => x.1 && x.2 :=
      continuous_of_discreteTopology
    have hflag : Continuous fun q : OnePoint ↥(T.1 ⊓ S.1ᗮ) => q.elim false fun _ => true :=
      continuous_of_discreteTopology
    have hvalue : Continuous (originValue 𝒰 S) := continuous_induced_dom
    have hleft : Continuous fun r : OriginLevel 𝒰 S × OnePoint ↥(T.1 ⊓ S.1ᗮ) =>
        r.2.elim false fun _ => true := hflag.comp continuous_snd
    have hright : Continuous fun r : OriginLevel 𝒰 S × OnePoint ↥(T.1 ⊓ S.1ᗮ) =>
        originValue 𝒰 S r.1 := hvalue.comp continuous_fst
    rw [hformula]
    exact hand.comp (hleft.prodMk hright)
  · have hconst : originValue 𝒰 T ∘ originTranslate 𝒰 S T hST = fun _ => false :=
      funext fun _ => if_neg hT
    rw [hconst]
    exact continuous_const

/-- `G` acts continuously on `OriginLevel`, as the value of a function at `0` is invariant. -/
theorem continuous_originConj (S : 𝒰.indexingSet) :
    Continuous fun r : G × OriginLevel 𝒰 S => originConj 𝒰 S r.1 r.2 := by
  refine continuous_induced_rng.2 ?_
  have hvalue : Continuous (originValue 𝒰 S) := continuous_induced_dom
  have hinv : (originValue 𝒰 S ∘ fun r : G × OriginLevel 𝒰 S => originConj 𝒰 S r.1 r.2) =
      originValue 𝒰 S ∘ Prod.snd := by
    funext r
    by_cases hS : S.1 = ⊥
    · refine (if_pos hS).trans (Eq.trans ?_ (if_pos hS).symm)
      exact congrArg r.2 (Subtype.ext (by
        show 𝒰.act r.1⁻¹ ((0 : ↥S.1ᗮ) : U) = ((0 : ↥S.1ᗮ) : U)
        rw [Submodule.coe_zero]
        exact map_zero _))
    · exact (if_neg hS).trans (if_neg hS).symm
  rw [hinv]
  exact hvalue.comp continuous_snd

/-- The variant of `boolFunGPrespectrum` with levels `OriginLevel`: the underlying sets and maps
are unchanged, and only the topology of level `0` is different. -/
def originGPrespectrum :
    GPrespectrum.{w, u, u} 𝒰 where
  space S := OriginLevel 𝒰 S
  base _ := fun _ => false
  structureMap S T hST :=
    ⟨originTranslate 𝒰 S T hST, continuous_originTranslate 𝒰 S T hST⟩
  structureMap_base := boolFunGPrespectrum 𝒰 |>.structureMap_base
  structureMap_infty := boolFunGPrespectrum 𝒰 |>.structureMap_infty
  structureMap_self := boolFunGPrespectrum 𝒰 |>.structureMap_self
  structureMap_trans := boolFunGPrespectrum 𝒰 |>.structureMap_trans
  act S a k := originConj 𝒰 S a k
  continuous_act :=
    continuous_originConj 𝒰
  act_one := boolFunGPrespectrum 𝒰 |>.act_one
  act_mul := boolFunGPrespectrum 𝒰 |>.act_mul
  act_base := boolFunGPrespectrum 𝒰 |>.act_base
  structureMap_act := boolFunGPrespectrum 𝒰 |>.structureMap_act

/-- The adjoint structure maps of `originGPrespectrum` are bijections. -/
theorem bijective_adjoint_origin (S T : 𝒰.indexingSet) (hST : S.1 ≤ T.1) :
    Function.Bijective ((originGPrespectrum 𝒰).adjointStructureMap S T hST) := by
  refine ⟨fun k l hkl => translate_injective 𝒰 S T hST fun b => ?_, fun θ => ?_⟩
  · exact congrArg (fun θ : ContinuousMap.BasedMap
      (∞ : OnePoint ↥(T.1 ⊓ S.1ᗮ)) ((originGPrespectrum 𝒰).base T) => θ.1 (OnePoint.some b)) hkl
  · obtain ⟨k, hk⟩ := exists_translate_eq 𝒰 S T hST fun b => θ.1 (OnePoint.some b)
    refine ⟨k, Subtype.ext (ContinuousMap.ext fun q => ?_)⟩
    induction q using OnePoint.rec with
    | infty => exact θ.2.symm
    | coe b => exact hk b

/-- If `∅` and the whole space are the only open sets of `B`, then the same holds for the space of
based maps into `B` with the compact-open topology. -/
theorem isOpen_basedMap_indiscrete {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (hB : ∀ O : Set B, IsOpen O → O = ∅ ∨ O = Set.univ) (a₀ : A) (b₀ : B)
    {P : Set (ContinuousMap.BasedMap a₀ b₀)} (hP : IsOpen P) : P = ∅ ∨ P = Set.univ := by
  -- the subbasic open sets are trivial, so the compact-open topology is the indiscrete one
  have hcoarse : (⊤ : TopologicalSpace C(A, B)) ≤ ContinuousMap.compactOpen := by
    refine le_generateFrom ?_
    rintro _ ⟨K, -, O, hO, rfl⟩
    refine (TopologicalSpace.isOpen_top_iff _).2 ?_
    obtain rfl | rfl := hB O hO
    · obtain rfl | ⟨a, ha⟩ := K.eq_empty_or_nonempty
      · right
        exact Set.eq_univ_of_forall fun k => Set.mapsTo_empty _ _
      · left
        exact Set.eq_empty_of_forall_notMem fun k hk => hk ha
    · right
      exact Set.eq_univ_of_forall fun k => Set.mapsTo_univ _ _
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hP
  obtain rfl | rfl := (TopologicalSpace.isOpen_top_iff O).1 (hcoarse O hO)
  exacts [Or.inl rfl, Or.inr rfl]

/-- A `G`-universe always contains an indexing space other than `0`. -/
theorem exists_indexingSet_ne_bot :
    ∃ S : 𝒰.indexingSet, S.1 ≠ ⊥ := by
  obtain ⟨x, hx, -⟩ := 𝒰.exists_fixed
  obtain ⟨Z, hfin, hstab, hspan⟩ := 𝒰.exists_invariant_le (ℝ ∙ x) inferInstance
  refine ⟨⟨Z, hfin, hstab⟩, fun hZ => hx ?_⟩
  have hxZ : x ∈ Z := hspan (Submodule.mem_span_singleton_self x)
  rw [show Z = ⊥ from hZ] at hxZ
  exact (Submodule.mem_bot ℝ).1 hxZ

/-- The prespectrum `originGPrespectrum 𝒰` fails to be a `G`-spectrum. Indeed `{k | k 0 = true}` is
open in level `0`, but for `S ≠ 0` its image under the bijection `σ̃ : E_0 → Ω^S E_S` is not open.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem originGPrespectrum_not_isSpectrum :
    ¬ GPrespectrum.IsSpectrum (originGPrespectrum 𝒰) := by
  intro hspec
  obtain ⟨S, hS⟩ := exists_indexingSet_ne_bot 𝒰
  let B : 𝒰.indexingSet := ⟨⊥, bot_mem_indexingSet 𝒰⟩
  have hhom := hspec B S bot_le
  have hval : ∀ k : OriginLevel 𝒰 S, originValue 𝒰 S k = false := fun _ => if_neg hS
  have htrue : originValue 𝒰 B (fun _ => true) = true := if_pos rfl
  have hfalse : originValue 𝒰 B (fun _ => false) = false := if_pos rfl
  have hcont : Continuous (originValue 𝒰 B) := continuous_induced_dom
  have hopen : IsOpen {k : OriginLevel 𝒰 B | originValue 𝒰 B k = true} :=
    (isOpen_discrete ({true} : Set Bool)).preimage hcont
  have hindisc : ∀ O : Set ((originGPrespectrum 𝒰).space S),
      IsOpen O → O = ∅ ∨ O = Set.univ := by
    intro O hO
    obtain ⟨b, -, rfl⟩ := isOpen_induced_iff.1 hO
    by_cases hb : false ∈ b
    · right
      exact Set.eq_univ_of_forall fun k => by
        show originValue 𝒰 S k ∈ b
        rw [hval k]
        exact hb
    · left
      refine Set.eq_empty_of_forall_notMem fun k hk => hb ?_
      have hk' : originValue 𝒰 S k ∈ b := hk
      rwa [hval k] at hk'
  rcases isOpen_basedMap_indiscrete hindisc _ _ (hhom.isOpenMap _ hopen) with hempty | huniv
  · exact (Set.eq_empty_iff_forall_notMem.1 hempty _) (Set.mem_image_of_mem _ htrue)
  · have hmem := Set.eq_univ_iff_forall.1 huniv
      ((originGPrespectrum 𝒰).adjointStructureMap B S bot_le (fun _ => false))
    obtain ⟨k, hk, hkeq⟩ := hmem
    rw [hhom.injective hkeq] at hk
    exact Bool.false_ne_true (hfalse.symm.trans hk)

/-- For a `G`-prespectrum to be a `G`-spectrum it is not enough that the adjoint structure maps
`σ̃ : E_S → Ω^{R-S} E_R` be bijective; the definition really asks for homeomorphisms.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem exists_bijective_adjoint_not_isSpectrum : ∃ E : GPrespectrum.{w, u, u} 𝒰,
    (∀ S R hSR, Function.Bijective (E.adjointStructureMap S R hSR)) ∧
      ¬ GPrespectrum.IsSpectrum E :=
  ⟨originGPrespectrum 𝒰, fun S R hSR => bijective_adjoint_origin 𝒰 S R hSR,
    originGPrespectrum_not_isSpectrum 𝒰⟩

end FunctionSpectrum


section SignVector

/-- The unit vector `(0, e₀)`, on which `-1` acts by a change of sign. -/
def signVec :
    WithLp 2 (↥realInfty × ↥realInfty) :=
  WithLp.toLp 2 (0, basisZero)

theorem norm_signVec :
    ‖signVec‖ = 1 := by
  have hunit : ‖basisZero‖ = 1 := orthonormal_single.1 0
  simp [signVec, hunit]

theorem signRealUniverse_act_signVec : signRealUniverse.act (-1) signVec = -signVec := by
  refine dbl_ext ?_ ?_
  · simp [signRealUniverse, signUniverse, signAct_fst, signVec]
  · simp [signRealUniverse, signUniverse, signAct_snd, signVec]

end SignVector

section Cofree

variable (𝒰 : GUniverse G U)

/-- The difference `R - P` of two indexing spaces has finite dimension. -/
theorem finiteDimensional_diff (P R : 𝒰.indexingSet) :
    FiniteDimensional ℝ ↥(R.1 ⊓ P.1ᗮ) := by
  have := R.2.1
  exact Submodule.finiteDimensional_inf_left _ _

/-- The sum map `(R - Q) × (Q - P) → R - P`, sending `(d, b)` to `b + d`. -/
def diffAdd {P Q R : 𝒰.indexingSet}
    (hPQ : P.1 ≤ Q.1) (hQR : Q.1 ≤ R.1) :
    ↥(R.1 ⊓ Q.1ᗮ) × ↥(Q.1 ⊓ P.1ᗮ) → ↥(R.1 ⊓ P.1ᗮ) :=
  fun s => ⟨s.2 + s.1, add_mem (hQR s.2.2.1) s.1.2.1,
    add_mem s.2.2.2 (Submodule.orthogonal_le hPQ s.1.2.2)⟩

/-- The extension of `(d, b) ↦ b + d` to one-point compactifications,
`S^{R-Q} × S^{Q-P} → S^{R-P}`. -/
def diffJoin {P Q R : 𝒰.indexingSet}
    (hPQ : P.1 ≤ Q.1) (hQR : Q.1 ≤ R.1) :
    C(OnePoint ↥(R.1 ⊓ Q.1ᗮ) × OnePoint ↥(Q.1 ⊓ P.1ᗮ), OnePoint ↥(R.1 ⊓ P.1ᗮ)) where
  toFun := smashExt (diffAdd 𝒰 hPQ hQR)
  continuous_toFun := by
    refine continuous_smashExt ?_ fun K _ hK => ?_
    · have hfst : Continuous fun s : ↥(R.1 ⊓ Q.1ᗮ) × ↥(Q.1 ⊓ P.1ᗮ) => (s.1 : U) :=
        continuous_subtype_val.comp continuous_fst
      have hsnd : Continuous fun s : ↥(R.1 ⊓ Q.1ᗮ) × ↥(Q.1 ⊓ P.1ᗮ) => (s.2 : U) :=
        continuous_subtype_val.comp continuous_snd
      exact (hsnd.add hfst).subtype_mk _
    · haveI hfinR := finiteDimensional_diff 𝒰 Q R
      haveI hfinQ := finiteDimensional_diff 𝒰 P Q
      obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
      refine ⟨Metric.closedBall 0 r, Metric.closedBall 0 r,
        Metric.isClosed_closedBall, isCompact_closedBall _ _,
        Metric.isClosed_closedBall, isCompact_closedBall _ _, ?_⟩
      rintro ⟨d, b⟩ hmem
      have hsum : ‖(b : U) + d‖ ≤ r := mem_closedBall_zero_iff.1 (hr hmem)
      have hparts := norm_le_of_inner_eq_zero
        (Submodule.inner_right_of_mem_orthogonal b.2.1 d.2.2)
      refine Set.mk_mem_prod ?_ ?_
      · rw [mem_closedBall_zero_iff, Submodule.coe_norm]
        exact hparts.2.trans hsum
      · rw [mem_closedBall_zero_iff, Submodule.coe_norm]
        exact hparts.1.trans hsum

/-- Every point of `S^{R-P}` comes from `S^{R-Q} × S^{Q-P}`. -/
theorem surjective_diffJoin {P Q R : 𝒰.indexingSet}
    (hPQ : P.1 ≤ Q.1) (hQR : Q.1 ≤ R.1) :
    Function.Surjective (diffJoin 𝒰 hPQ hQR) := by
  have := Q.2.1
  intro z
  induction z using OnePoint.rec with
  | infty => exact ⟨(∞, ∞), rfl⟩
  | coe x =>
    obtain ⟨b, hb, d, hd, hx⟩ := Q.1.exists_add_mem_mem_orthogonal (x : U)
    have hdR : d ∈ R.1 := by
      have hdiff : (x : U) - b ∈ R.1 := sub_mem x.2.1 (hQR hb)
      rwa [hx, add_sub_cancel_left] at hdiff
    have hbP : b ∈ P.1ᗮ := by
      have hdiff : (x : U) - d ∈ P.1ᗮ := sub_mem x.2.2 (Submodule.orthogonal_le hPQ hd)
      rwa [hx, add_sub_cancel_right] at hdiff
    refine ⟨((⟨d, hdR, hd⟩ : ↥(R.1 ⊓ Q.1ᗮ)), (⟨b, hb, hbP⟩ : ↥(Q.1 ⊓ P.1ᗮ))), ?_⟩
    exact congrArg OnePoint.some (Subtype.ext hx.symm)

/-- When `R ⊆ R'`, the induced inclusion of spheres `S^{R-P} → S^{R'-P}`. -/
def diffIncl (P : 𝒰.indexingSet)
    {R R' : 𝒰.indexingSet} (hR : R.1 ≤ R'.1) :
    C(OnePoint ↥(R.1 ⊓ P.1ᗮ), OnePoint ↥(R'.1 ⊓ P.1ᗮ)) :=
  let ι := Submodule.inclusion (inf_le_inf_right P.1ᗮ hR)
  ⟨OnePoint.map ι, by
    haveI hfin := finiteDimensional_diff 𝒰 P R
    have hι : IsClosedEmbedding ι := LinearMap.isClosedEmbedding_of_injective <|
      LinearMap.ker_eq_bot.2 <| Submodule.inclusion_injective _
    refine OnePoint.continuous_map hι.continuous ?_
    simpa only [Filter.coclosedCompact_eq_cocompact] using hι.tendsto_cocompact⟩

/-- The map underlying the homeomorphism `S^P ≅ S^{P-0}`. -/
def sphereToDiff (P : 𝒰.indexingSet) :
    C(OnePoint ↥P.1,
      OnePoint ↥(P.1 ⊓ (⊥ : Submodule ℝ U)ᗮ)) :=
  let ψ : ↥P.1 ≃ₜ ↥(P.1 ⊓ (⊥ : Submodule ℝ U)ᗮ) := Homeomorph.setCongr (by simp)
  ⟨ψ.onePointCongr, ψ.onePointCongr.continuous⟩

variable {T : Type u}
variable [TopologicalSpace T]
variable (t₀ : T)

/-- Restrict a function on `Pᗮ` to `R - P`, and give it the value `t₀` at the point `∞` of
`S^{R-P}`. -/
def extendFun (P R : 𝒰.indexingSet)
    (k : ↥P.1ᗮ → T) (q : OnePoint ↥(R.1 ⊓ P.1ᗮ)) : T :=
  q.elim t₀ fun x => k ⟨x, x.2.2⟩

/-- The level at `P` of the cofree `G`-spectrum on `(T, t₀)`. Its points are the functions on `Pᗮ`
whose restriction to each `R - P` is continuous with limit `t₀` at infinity; in other words, it is
the limit of the mapping spaces `map_*(S^{R-P}, T)`. -/
def CofreeLevel (P : 𝒰.indexingSet) :
    Type u :=
  {k : ↥P.1ᗮ → T // ∀ R, Continuous (extendFun 𝒰 t₀ P R k)}

/-- The projection of level `P` to `map(S^{R-P}, T)`. -/
def cofreeRes (P R : 𝒰.indexingSet)
    (k : CofreeLevel 𝒰 t₀ P) : C(OnePoint ↥(R.1 ⊓ P.1ᗮ), T) :=
  ⟨extendFun 𝒰 t₀ P R k.1, k.2 R⟩

instance (P : 𝒰.indexingSet) :
    TopologicalSpace (CofreeLevel 𝒰 t₀ P) :=
  TopologicalSpace.induced
    (fun k R => cofreeRes 𝒰 t₀ P R k) inferInstance

theorem continuous_cofreeRes (P R : 𝒰.indexingSet) : Continuous (cofreeRes 𝒰 t₀ P R) := by
  have hall : Continuous fun (k : CofreeLevel 𝒰 t₀ P) (N : 𝒰.indexingSet) =>
      cofreeRes 𝒰 t₀ P N k := continuous_induced_dom
  exact (continuous_apply R).comp hall

/-- Continuity of a map into a level can be tested on the restrictions. -/
theorem continuous_to_cofreeLevel {A : Type*} [TopologicalSpace A]
    {P : 𝒰.indexingSet} {F : A → CofreeLevel 𝒰 t₀ P}
    (hF : ∀ R, Continuous fun a => cofreeRes 𝒰 t₀ P R (F a)) :
    Continuous F := by
  refine continuous_induced_rng.2 ?_
  exact continuous_pi hF

/-- A point of a level is determined by its values. -/
theorem cofreeLevel_ext {P : 𝒰.indexingSet}
    {k l : CofreeLevel 𝒰 t₀ P} (hkl : ∀ x, k.1 x = l.1 x) : k = l :=
  Subtype.ext (funext fun x => hkl x)

/-- If `T` is Hausdorff, then so is each level of the cofree spectrum on it. -/
theorem t2Space_cofreeLevel
    [T2Space T] (P : 𝒰.indexingSet) : T2Space (CofreeLevel 𝒰 t₀ P) := by
  refine T2Space.of_injective_continuous
    (f := fun k R => cofreeRes 𝒰 t₀ P R k) ?_ continuous_induced_dom
  intro k l hkl
  refine cofreeLevel_ext 𝒰 t₀ fun x => ?_
  obtain ⟨N, hfin, hstab, hspan⟩ := 𝒰.exists_invariant_le (ℝ ∙ (x : U)) inferInstance
  exact congrArg
    (fun r => r (OnePoint.some ⟨x, hspan (Submodule.mem_span_singleton_self _), x.2⟩))
    (congrFun hkl ⟨N, hfin, hstab⟩)

omit [TopologicalSpace T] in
/-- Extending to `S^{R'-P}` and then pulling back along `S^{R-P} → S^{R'-P}` is the same as
extending to `S^{R-P}`. -/
theorem extendFun_diffIncl (P : 𝒰.indexingSet)
    {R R' : 𝒰.indexingSet} (hR : R.1 ≤ R'.1)
    (k : ↥P.1ᗮ → T) (q : OnePoint ↥(R.1 ⊓ P.1ᗮ)) :
    extendFun 𝒰 t₀ P R' k (diffIncl 𝒰 P hR q) = extendFun 𝒰 t₀ P R k q := by
  induction q using OnePoint.rec <;> rfl

/-- The translate `k(b + ·)` as a function on `Qᗮ`; at `b = ∞` it is constant with value `t₀`. -/
def shiftFun {P Q : 𝒰.indexingSet}
    (hPQ : P.1 ≤ Q.1) (k : ↥P.1ᗮ → T) (b : OnePoint ↥(Q.1 ⊓ P.1ᗮ)) :
    ↥Q.1ᗮ → T :=
  fun y => b.elim t₀ fun x =>
    k ⟨(x : U) + y, add_mem x.2.2 (Submodule.orthogonal_le hPQ y.2)⟩

omit [TopologicalSpace T] in
/-- The restriction of `k(b + ·)` to `R - Q` is `k|_{R-P}` composed with `· + b`. -/
theorem extendFun_shiftFun {P Q R : 𝒰.indexingSet}
    (hPQ : P.1 ≤ Q.1) (hQR : Q.1 ≤ R.1) (k : ↥P.1ᗮ → T)
    (b : OnePoint ↥(Q.1 ⊓ P.1ᗮ)) (d : OnePoint ↥(R.1 ⊓ Q.1ᗮ)) :
    extendFun 𝒰 t₀ Q R (shiftFun 𝒰 t₀ hPQ k b) d =
      extendFun 𝒰 t₀ P R k (diffJoin 𝒰 hPQ hQR (d, b)) := by
  induction d using OnePoint.rec with
  | infty => rfl
  | coe y => induction b using OnePoint.rec <;> rfl

/-- Any two indexing spaces lie in a common one. -/
theorem exists_ge_ge (P Q : 𝒰.indexingSet) :
    ∃ R : 𝒰.indexingSet, P.1 ≤ R.1 ∧ Q.1 ≤ R.1 := by
  refine ⟨⟨P.1 ⊔ Q.1, sup_mem_indexingSet 𝒰 P.2 Q.2⟩, ?_, ?_⟩
  · exact le_sup_left
  · exact le_sup_right

/-- The translate `k(b + ·)` satisfies the conditions defining level `Q`. -/
theorem continuous_extendFun_shiftFun {P Q : 𝒰.indexingSet}
    (hPQ : P.1 ≤ Q.1) (k : CofreeLevel 𝒰 t₀ P)
    (b : OnePoint ↥(Q.1 ⊓ P.1ᗮ)) (R : 𝒰.indexingSet) :
    Continuous (extendFun 𝒰 t₀ Q R (shiftFun 𝒰 t₀ hPQ k.1 b)) := by
  obtain ⟨N, hRN, hQN⟩ := exists_ge_ge 𝒰 R Q
  have hbig : Continuous (extendFun 𝒰 t₀ Q N (shiftFun 𝒰 t₀ hPQ k.1 b)) := by
    have hjoin : Continuous fun d : OnePoint ↥(N.1 ⊓ Q.1ᗮ) => diffJoin 𝒰 hPQ hQN (d, b) :=
      (diffJoin 𝒰 hPQ hQN).continuous.comp (continuous_id.prodMk continuous_const)
    exact ((cofreeRes 𝒰 t₀ P N k).continuous.comp hjoin).congr
      fun d => (extendFun_shiftFun 𝒰 t₀ hPQ hQN k.1 b d).symm
  exact (hbig.comp (diffIncl 𝒰 Q hRN).continuous).congr
    fun q => extendFun_diffIncl 𝒰 t₀ Q hRN _ q

/-- The structure map `σ_{P,Q}(k, b) = k(b + ·)` from level `P` to level `Q`. -/
def cofreeShift {P Q : 𝒰.indexingSet}
    (hPQ : P.1 ≤ Q.1) (s : CofreeLevel 𝒰 t₀ P × OnePoint ↥(Q.1 ⊓ P.1ᗮ)) :
    CofreeLevel 𝒰 t₀ Q :=
  ⟨shiftFun 𝒰 t₀ hPQ s.1.1 s.2,
    continuous_extendFun_shiftFun 𝒰 t₀ hPQ s.1 s.2⟩

theorem continuous_cofreeShift {P Q : 𝒰.indexingSet}
    (hPQ : P.1 ≤ Q.1) : Continuous (cofreeShift 𝒰 t₀ hPQ) := by
  refine continuous_to_cofreeLevel 𝒰 t₀ fun R => ?_
  apply ContinuousMap.continuous_of_continuous_uncurry
  obtain ⟨N, hRN, hQN⟩ := exists_ge_ge 𝒰 R Q
  haveI hfin := finiteDimensional_diff 𝒰 P N
  have hres : Continuous fun s : (CofreeLevel 𝒰 t₀ P × OnePoint ↥(Q.1 ⊓ P.1ᗮ)) ×
      OnePoint ↥(R.1 ⊓ Q.1ᗮ) => cofreeRes 𝒰 t₀ P N s.1.1 :=
    (continuous_cofreeRes 𝒰 t₀ P N).comp (continuous_fst.comp continuous_fst)
  have hpt : Continuous fun s : (CofreeLevel 𝒰 t₀ P × OnePoint ↥(Q.1 ⊓ P.1ᗮ)) ×
      OnePoint ↥(R.1 ⊓ Q.1ᗮ) => diffJoin 𝒰 hPQ hQN (diffIncl 𝒰 Q hRN s.2, s.1.2) :=
    (diffJoin 𝒰 hPQ hQN).continuous.comp
      (((diffIncl 𝒰 Q hRN).continuous.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_fst))
  exact (continuous_eval.comp (hres.prodMk hpt)).congr fun s =>
    ((extendFun_diffIncl 𝒰 t₀ Q hRN _ s.2).symm.trans
      (extendFun_shiftFun 𝒰 t₀ hPQ hQN s.1.1.1 s.1.2 _)).symm

variable [DiscreteTopology G]

/-- The action of `G` on a level, `(a k)(x) = k(a⁻¹ x)`. -/
def cofreeAct (P : 𝒰.indexingSet)
    (a : G) (k : CofreeLevel 𝒰 t₀ P) : CofreeLevel 𝒰 t₀ P :=
  ⟨fun x => k.1 ⟨𝒰.act a⁻¹ x, act_mem_orthogonal 𝒰 P a⁻¹ x.2⟩, fun R =>
    ((cofreeRes 𝒰 t₀ P R k).continuous.comp (actHomeo 𝒰
      ⟨R.1 ⊓ P.1ᗮ, inf_orthogonal_mem_indexingSet 𝒰 P.2 R.2⟩ a⁻¹).onePointCongr.continuous).congr
      fun q => by induction q using OnePoint.rec <;> rfl⟩

/-- The cofree `G`-prespectrum on a based space `(T, t₀)`. Its level at `P` is
`lim_R map_*(S^{R-P}, T)`, its structure maps are `σ_{P,Q}(k, b) = k(b + ·)`, and `G` acts by
`(a k)(x) = k(a⁻¹ x)`. -/
def cofreeGPrespectrum :
    GPrespectrum.{w, u, u} 𝒰 where
  space := CofreeLevel 𝒰 t₀
  base P := ⟨fun _ => t₀, fun R =>
    (continuous_const (y := t₀)).congr fun q => by induction q using OnePoint.rec <;> rfl⟩
  structureMap P Q hPQ :=
    ⟨cofreeShift 𝒰 t₀ hPQ, continuous_cofreeShift 𝒰 t₀ hPQ⟩
  structureMap_base P Q hPQ b := cofreeLevel_ext 𝒰 t₀ fun _ => by
    induction b using OnePoint.rec <;> rfl
  structureMap_infty := fun _ _ _ _ =>
    cofreeLevel_ext 𝒰 t₀ fun _ => rfl
  structureMap_self P k := cofreeLevel_ext 𝒰 t₀ fun y =>
    congrArg k.1 (Subtype.ext (zero_add (y : U)))
  structureMap_trans _ _ _ _ _ k x x' := cofreeLevel_ext 𝒰 t₀ fun y =>
    congrArg k.1 (Subtype.ext (add_assoc (x : U) x' y).symm)
  act := cofreeAct 𝒰 t₀
  continuous_act P := continuous_prod_of_discrete_left.2 fun a =>
    continuous_to_cofreeLevel 𝒰 t₀ fun R =>
      ((ContinuousMap.continuous_precomp
        ⟨_, (actHomeo 𝒰 ⟨R.1 ⊓ P.1ᗮ, inf_orthogonal_mem_indexingSet 𝒰 P.2 R.2⟩
          a⁻¹).onePointCongr.continuous⟩).comp (continuous_cofreeRes 𝒰 t₀ P R)).congr
        fun k => ContinuousMap.ext fun q => by induction q using OnePoint.rec <;> rfl
  act_one P k := cofreeLevel_ext 𝒰 t₀ fun y => congrArg k.1 (Subtype.ext (by
    show 𝒰.act 1⁻¹ (y : U) = y
    rw [inv_one, map_one]
    rfl))
  act_mul P a b k := cofreeLevel_ext 𝒰 t₀ fun y => congrArg k.1 (Subtype.ext (by
    show 𝒰.act (a * b)⁻¹ (y : U) = 𝒰.act b⁻¹ (𝒰.act a⁻¹ y)
    rw [mul_inv_rev, map_mul]
    rfl))
  act_base _ _ := rfl
  structureMap_act P Q hPQ a k x x' hx := cofreeLevel_ext 𝒰 t₀ fun y =>
    congrArg k.1 (Subtype.ext (by
      show 𝒰.act a⁻¹ ((x' : U) + y) = x + 𝒰.act a⁻¹ y
      rw [map_add, hx, map_inv]
      rw [LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply]))

variable {V W : 𝒰.indexingSet}
variable (h : V.1 ≤ W.1)
variable (φ : ContinuousMap.BasedMap
  (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) ((cofreeGPrespectrum 𝒰 t₀).base W))

variable {P Q : 𝒰.indexingSet} (hPQ : P.1 ≤ Q.1)
  (β : ContinuousMap.BasedMap (∞ : OnePoint ↥(Q.1 ⊓ P.1ᗮ))
    ((cofreeGPrespectrum 𝒰 t₀).base Q))

/-- The function on `Pᗮ` assembled from the values of `β`: write `v` as `π v + (v - π v)`, with `π`
the projection to `Q`, and evaluate `β(π v)` at the second summand. -/
def unshiftFun : ↥P.1ᗮ → T := fun v =>
  have := Q.2.1
  (β.1 (OnePoint.some ⟨Q.1.starProjection (v : U), Q.1.starProjection_apply_mem _, by
    have hv := sub_mem v.2
      (Submodule.orthogonal_le hPQ (Q.1.sub_starProjection_mem_orthogonal (v : U)))
    rwa [sub_sub_cancel] at hv⟩)).1
    ⟨(v : U) - Q.1.starProjection (v : U), Q.1.sub_starProjection_mem_orthogonal _⟩

theorem unshiftFun_add
    (x : ↥(Q.1 ⊓ P.1ᗮ)) (y : ↥Q.1ᗮ) :
    unshiftFun 𝒰 t₀ hPQ β
        ⟨x + y, add_mem x.2.2 (Submodule.orthogonal_le hPQ y.2)⟩ =
      (β.1 (OnePoint.some x)).1 y := by
  have := Q.2.1
  have hx : Q.1.starProjection (x : U) = x := Submodule.starProjection_eq_self_iff.2 x.2.1
  have hy : Q.1.starProjection (y : U) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff Q.1).2 y.2
  have hsum : Q.1.starProjection ((x : U) + y) = x := by
    rw [map_add, hx, hy, add_zero]
  have hrest : (x : U) + y - Q.1.starProjection ((x : U) + y) = y := by
    rw [hsum, add_sub_cancel_left]
  refine congrArg₂ (fun (p : ↥(Q.1 ⊓ P.1ᗮ)) (r : ↥Q.1ᗮ) => (β.1 (OnePoint.some p)).1 r)
    (Subtype.ext hsum) (Subtype.ext ?_)
  exact hrest

/-- Translating `unshiftFun β` by `s` gives back `β s`. -/
theorem shiftFun_unshiftFun
    (s : OnePoint ↥(Q.1 ⊓ P.1ᗮ)) :
    shiftFun 𝒰 t₀ hPQ (unshiftFun 𝒰 t₀ hPQ β) s = (β.1 s).1 := by
  induction s using OnePoint.rec with
  | coe x => exact funext fun y => unshiftFun_add 𝒰 t₀ hPQ β x y
  | infty =>
    have hbase := congrArg Subtype.val β.2
    exact hbase.symm

/-- For `R ⊇ Q`, pulling `unshiftFun β` back from `S^{R-P}` to `S^{R-Q} × S^{Q-P}` gives the map
`(d, b) ↦ β(b)(d)`. -/
theorem extendFun_unshiftFun {R : 𝒰.indexingSet}
    (hQR : Q.1 ≤ R.1) (s : OnePoint ↥(R.1 ⊓ Q.1ᗮ) × OnePoint ↥(Q.1 ⊓ P.1ᗮ)) :
    extendFun 𝒰 t₀ P R (unshiftFun 𝒰 t₀ hPQ β) (diffJoin 𝒰 hPQ hQR s) =
      cofreeRes 𝒰 t₀ Q R (β.1 s.2) s.1 := by
  have hsplit := extendFun_shiftFun 𝒰 t₀ hPQ hQR (unshiftFun 𝒰 t₀ hPQ β) s.2 s.1
  rw [shiftFun_unshiftFun] at hsplit
  exact hsplit.symm

theorem continuous_extendFun_unshiftFun (R : 𝒰.indexingSet) :
    Continuous (extendFun 𝒰 t₀ P R (unshiftFun 𝒰 t₀ hPQ β)) := by
  obtain ⟨N, hRN, hQN⟩ := exists_ge_ge 𝒰 R Q
  haveI hfinPQ := finiteDimensional_diff 𝒰 P Q
  haveI hfinPN := finiteDimensional_diff 𝒰 P N
  haveI hfinQN := finiteDimensional_diff 𝒰 Q N
  have hquot : IsQuotientMap (diffJoin 𝒰 hPQ hQN) :=
    (diffJoin 𝒰 hPQ hQN).continuous.isClosedMap.isQuotientMap (diffJoin 𝒰 hPQ hQN).continuous
      (surjective_diffJoin 𝒰 hPQ hQN)
  -- First the larger space `N`, which contains `Q`; then restrict to `R`.
  have hbig : Continuous (extendFun 𝒰 t₀ P N (unshiftFun 𝒰 t₀ hPQ β)) := by
    refine hquot.continuous_iff.2 ?_
    exact (continuous_eval.comp
      (((continuous_cofreeRes 𝒰 t₀ Q N).comp (β.1.continuous.comp continuous_snd)).prodMk
        continuous_fst)).congr
      fun s => (extendFun_unshiftFun 𝒰 t₀ hPQ β hQN s).symm
  exact (hbig.comp (diffIncl 𝒰 P hRN).continuous).congr (extendFun_diffIncl 𝒰 t₀ P hRN _)

/-- The element of level `P` that the adjoint structure map sends to `β`: it takes `x + y` to
`β(x)(y)`. -/
def cofreeUnshift :
    CofreeLevel 𝒰 t₀ P :=
  ⟨unshiftFun 𝒰 t₀ hPQ β,
    continuous_extendFun_unshiftFun 𝒰 t₀ hPQ β⟩

theorem continuous_cofreeUnshift :
    Continuous (cofreeUnshift 𝒰 t₀ hPQ) := by
  refine continuous_to_cofreeLevel 𝒰 t₀ fun R => ?_
  obtain ⟨N, hRN, hQN⟩ := exists_ge_ge 𝒰 R Q
  haveI hfinPQ := finiteDimensional_diff 𝒰 P Q
  haveI hfinPN := finiteDimensional_diff 𝒰 P N
  haveI hfinQN := finiteDimensional_diff 𝒰 Q N
  -- The product of an identity with the proper map `diffJoin` is again a quotient map.
  have hquot := (isProperMap_id.prodMap (diffJoin 𝒰 hPQ hQN).continuous.isProperMap
    (X := ContinuousMap.BasedMap
      (∞ : OnePoint ↥(Q.1 ⊓ P.1ᗮ)) ((cofreeGPrespectrum 𝒰 t₀).base Q))).isClosedMap.isQuotientMap
    (continuous_id.prodMap (diffJoin 𝒰 hPQ hQN).continuous)
    (Function.surjective_id.prodMap (surjective_diffJoin 𝒰 hPQ hQN))
  have hbig : Continuous fun γ => cofreeRes 𝒰 t₀ P N (cofreeUnshift 𝒰 t₀ hPQ γ) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    refine hquot.continuous_iff.2 ?_
    exact (continuous_eval.comp
      (((continuous_cofreeRes 𝒰 t₀ Q N).comp (continuous_eval.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_snd.comp continuous_snd)))).prodMk
        (continuous_fst.comp continuous_snd))).congr
      fun s => (extendFun_unshiftFun 𝒰 t₀ hPQ s.1 hQN s.2).symm
  exact ((ContinuousMap.continuous_precomp (diffIncl 𝒰 P hRN)).comp hbig).congr fun γ =>
    ContinuousMap.ext (extendFun_diffIncl 𝒰 t₀ P hRN _)

/-- The cofree `G`-prespectrum is a `G`-spectrum: by the exponential law, its adjoint structure
maps are homeomorphisms.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem isSpectrum_cofreeGPrespectrum :
    GPrespectrum.IsSpectrum
      (cofreeGPrespectrum 𝒰 t₀) := by
  intro A B hAB
  let e : (cofreeGPrespectrum 𝒰 t₀).space A ≃ₜ ContinuousMap.BasedMap
      (∞ : OnePoint ↥(B.1 ⊓ A.1ᗮ)) ((cofreeGPrespectrum 𝒰 t₀).base B) :=
    { toFun := (cofreeGPrespectrum 𝒰 t₀).adjointStructureMap A B hAB
      invFun := cofreeUnshift 𝒰 t₀ hAB
      left_inv := fun k => cofreeLevel_ext 𝒰 t₀ fun v => by
        have := B.2.1
        exact congrArg k.1 (Subtype.ext (add_sub_cancel (B.1.starProjection (v : U)) (v : U)))
      right_inv := fun γ => Subtype.ext (ContinuousMap.ext fun s =>
        Subtype.ext (shiftFun_unshiftFun 𝒰 t₀ hAB γ s))
      continuous_toFun :=
        ((cofreeGPrespectrum 𝒰 t₀).structureMap A B hAB).curry.continuous.subtype_mk _
      continuous_invFun := continuous_cofreeUnshift 𝒰 t₀ hAB }
  exact e.isHomeomorph

/-- The cofree `G`-prespectrum on `(T, t₀)`, bundled as a `G`-spectrum. -/
def cofreeGSpectrum :
    GSpectrum.{w, u, u} 𝒰 :=
  ⟨cofreeGPrespectrum 𝒰 t₀,
    isSpectrum_cofreeGPrespectrum 𝒰 t₀⟩

end Cofree

section Twist

variable (𝒰 : GUniverse.{w, u} G U) (D : GPrespectrum.{w, u, u} 𝒰)

/-- The self-homeomorphism of `S^{Q-P}` given by the action of `a`. -/
def diffAct (P Q : 𝒰.indexingSet) (a : G) :
    OnePoint ↥(Q.1 ⊓ P.1ᗮ) ≃ₜ OnePoint ↥(Q.1 ⊓ P.1ᗮ) :=
  (actHomeo 𝒰
    ⟨Q.1 ⊓ P.1ᗮ, inf_orthogonal_mem_indexingSet 𝒰 P.2 Q.2⟩ a).onePointCongr

/-- The twist of `E` by `a`: the same spaces, with `a` applied to the sphere coordinate before the
structure map, `(y, s) ↦ σ(y, a s)`. -/
def twist (a : G)
    (E : Prespectrum.{u, u} 𝒰.indexingSet) : Prespectrum.{u, u} 𝒰.indexingSet where
  space := E.space
  base := E.base
  structureMap P Q hPQ := (E.structureMap P Q hPQ).comp
    ((ContinuousMap.id _).prodMap
      ⟨diffAct 𝒰 P Q a, (diffAct 𝒰 P Q a).continuous⟩)
  structureMap_base P Q hPQ _ := E.structureMap_base P Q hPQ _
  structureMap_infty P Q hPQ := E.structureMap_infty P Q hPQ
  structureMap_self P y := (congrArg (fun s => E.structureMap P P le_rfl (y, OnePoint.some s))
    (Subtype.ext (map_zero (𝒰.act a)))).trans (E.structureMap_self P y)
  structureMap_trans P₁ P₂ P₃ i j y s t :=
    (E.structureMap_trans P₁ P₂ P₃ i j y _ _).trans
      (congrArg (fun r => E.structureMap P₁ P₃ (i.trans j) (y, OnePoint.some r))
        (Subtype.ext (map_add (𝒰.act a) (s : U) t).symm))

/-- Twisting preserves spectra: the adjoint structure maps change by a homeomorphism. -/
def twistSpectrum (a : G)
    (E : Spectrum.{u, u} 𝒰.indexingSet) :
    Spectrum.{u, u} 𝒰.indexingSet :=
  ⟨twist 𝒰 a E.obj, fun P Q hPQ => by
    let c := (Homeomorph.arrowCongr (diffAct 𝒰 P Q a).symm
      (Homeomorph.refl (E.obj.space Q))).subtype
      (p := fun k => k ∞ = E.obj.base Q) (q := fun k => k ∞ = E.obj.base Q) fun _ => Iff.rfl
    have hc : (twist 𝒰 a E.obj).adjointStructureMap P Q hPQ =
        c ∘ E.obj.adjointStructureMap P Q hPQ := by
      funext y
      exact Subtype.ext (ContinuousMap.ext fun _ => rfl)
    rw [hc]
    exact c.isHomeomorph.comp (E.property P Q hPQ)⟩

/-- Acting by `a` on a `G`-prespectrum `D` is a map of prespectra from `D` to its twist by `a`. -/
def twistHom (a : G) :
    D.toPrespectrum ⟶ twist 𝒰 a D.toPrespectrum where
  map P := ⟨D.act P a,
    (D.continuous_act P).comp (continuous_const.prodMk continuous_id)⟩
  map_base P := D.act_base P a
  map_structureMap P Q hPQ p := by
    obtain ⟨y, s⟩ := p
    induction s using OnePoint.rec with
    | infty =>
      show D.act Q a (D.structureMap P Q hPQ (y, ∞)) = D.structureMap P Q hPQ (D.act P a y, ∞)
      rw [D.structureMap_infty, D.structureMap_infty]
      exact D.act_base Q a
    | coe x => exact (D.structureMap_act P Q hPQ a y x _ rfl).symm

/-- Twisting by `a` on maps: the underlying maps do not change. -/
def twistMap (a : G)
    {E F : Prespectrum.{u, u} 𝒰.indexingSet} (m : E ⟶ F) :
    twist 𝒰 a E ⟶ twist 𝒰 a F where
  map := m.map
  map_base := m.map_base
  map_structureMap P Q hPQ _ := m.map_structureMap P Q hPQ _

/-- The map that `a` induces on the spectrification of `D`, with values in the twist by `a`. It
comes from the action on `D` by the universal property. -/
def freeAct (a : G) :
    Prespectrum.spectrification D.toPrespectrum ⟶
      twistSpectrum 𝒰 a (Prespectrum.spectrification D.toPrespectrum) :=
  Prespectrum.descend
    (twistHom 𝒰 D a ≫ twistMap 𝒰 a (Prespectrum.toSpectrification _))

/-- The unit of the spectrification commutes with the actions of `a`. -/
theorem freeAct_unit (a : G) (P : 𝒰.indexingSet) (y : D.space P) :
    (freeAct 𝒰 D a).hom.map P ((Prespectrum.toSpectrification D.toPrespectrum).map P y) =
      (Prespectrum.toSpectrification D.toPrespectrum).map P (D.act P a y) := by
  have htri := Prespectrum.toSpectrification_descend
    (Z := twistSpectrum 𝒰 a (Prespectrum.spectrification D.toPrespectrum))
    (twistHom 𝒰 D a ≫ twistMap 𝒰 a (Prespectrum.toSpectrification D.toPrespectrum))
  have hP := congrFun (congrArg Prespectrum.Hom.map htri) P
  exact DFunLike.congr_fun hP y

theorem freeAct_mul (a b : G) (P : 𝒰.indexingSet)
    (y : (Prespectrum.spectrification D.toPrespectrum).obj.space P) :
    (freeAct 𝒰 D (a * b)).hom.map P y =
      (freeAct 𝒰 D a).hom.map P ((freeAct 𝒰 D b).hom.map P y) := by
  -- Acting by `b` and then by `a` is a map into the twist by `a * b`.
  let comb : Prespectrum.spectrification D.toPrespectrum ⟶
      twistSpectrum 𝒰 (a * b) (Prespectrum.spectrification D.toPrespectrum) :=
    ObjectProperty.homMk
      { map := fun Q => ((freeAct 𝒰 D a).hom.map Q).comp ((freeAct 𝒰 D b).hom.map Q)
        map_base := fun Q => (congrArg ((freeAct 𝒰 D a).hom.map Q)
          ((freeAct 𝒰 D b).hom.map_base Q)).trans ((freeAct 𝒰 D a).hom.map_base Q)
        map_structureMap := fun Q R hQR p => by
          obtain ⟨z, s⟩ := p
          refine ((congrArg ((freeAct 𝒰 D a).hom.map R)
            ((freeAct 𝒰 D b).hom.map_structureMap Q R hQR (z, s))).trans
            ((freeAct 𝒰 D a).hom.map_structureMap Q R hQR _)).trans ?_
          refine congrArg (fun r => (Prespectrum.spectrification D.toPrespectrum).obj.structureMap
            Q R hQR ((freeAct 𝒰 D a).hom.map Q ((freeAct 𝒰 D b).hom.map Q z), r)) ?_
          induction s using OnePoint.rec with
          | infty => rfl
          | coe x => exact congrArg OnePoint.some (Subtype.ext
              (show 𝒰.act a (𝒰.act b x) = 𝒰.act (a * b) x by rw [map_mul]; rfl)) }
  -- It agrees with the action of `a * b` on `D`, hence on the spectrification.
  have hcomb : freeAct 𝒰 D (a * b) = comb := Prespectrum.spectrification_hom_ext <|
    Prespectrum.Hom.ext <| funext fun Q => ContinuousMap.ext fun z => by
      refine (freeAct_unit 𝒰 D (a * b) Q z).trans ?_
      rw [D.act_mul]
      rw [← freeAct_unit, ← freeAct_unit]
      rfl
  rw [hcomb]
  rfl

theorem freeAct_one (P : 𝒰.indexingSet)
    (y : (Prespectrum.spectrification D.toPrespectrum).obj.space P) :
    (freeAct 𝒰 D 1).hom.map P y = y := by
  -- The identity is also a map into the twist by `1`.
  let same : Prespectrum.spectrification D.toPrespectrum ⟶ twistSpectrum 𝒰 1
      (Prespectrum.spectrification D.toPrespectrum) :=
    ObjectProperty.homMk
      { map := fun Q => .id _
        map_base := fun _ => rfl
        map_structureMap := fun Q R hQR p => by
          obtain ⟨z, s⟩ := p
          refine congrArg (fun r => (Prespectrum.spectrification D.toPrespectrum).obj.structureMap
            Q R hQR (z, r)) ?_
          induction s using OnePoint.rec with
          | infty => rfl
          | coe x => exact congrArg OnePoint.some (Subtype.ext
              (show (x : U) = 𝒰.act 1 x by rw [map_one]; rfl)) }
  have hsame : freeAct 𝒰 D 1 = same := Prespectrum.spectrification_hom_ext <|
    Prespectrum.Hom.ext <| funext fun Q => ContinuousMap.ext fun z => by
      refine (freeAct_unit 𝒰 D 1 Q z).trans ?_
      rw [D.act_one]
      rfl
  rw [hsame]
  rfl

variable [DiscreteTopology G]

/-- For discrete `G`, the spectrification `L D` of a `G`-prespectrum `D` with its induced action,
as a `G`-spectrum. -/
def freeGSpectrum :
    GSpectrum.{w, u, u} 𝒰 :=
  ⟨{ toPrespectrum :=
       (Prespectrum.spectrification D.toPrespectrum).obj
     act := fun P a => (freeAct 𝒰 D a).hom.map P
     continuous_act := fun P =>
       continuous_prod_of_discrete_left.2 fun a => ((freeAct 𝒰 D a).hom.map P).continuous
     act_one := freeAct_one 𝒰 D
     act_mul := fun P a b y => freeAct_mul 𝒰 D a b P y
     act_base := fun P a => (freeAct 𝒰 D a).hom.map_base P
     structureMap_act := fun P Q hPQ a y s t hst => by
       refine Eq.trans ?_
         ((freeAct 𝒰 D a).hom.map_structureMap P Q hPQ (y, OnePoint.some s)).symm
       exact congrArg (fun r => (Prespectrum.spectrification D.toPrespectrum).obj.structureMap
         P Q hPQ ((freeAct 𝒰 D a).hom.map P y, OnePoint.some r))
         (Subtype.ext hst) }, (Prespectrum.spectrification D.toPrespectrum).property⟩

/-- The unit of the spectrification as a map of `G`-prespectra `D → L D`. -/
def toFreeGSpectrum :
    D ⟶ (freeGSpectrum 𝒰 D).obj :=
  ⟨Prespectrum.toSpectrification D.toPrespectrum, fun P a y => (freeAct_unit 𝒰 D a P y).symm⟩

/-- The universal property of `L D`: a `G`-map from `D` into a `G`-spectrum extends along the unit
to exactly one map of `G`-spectra.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem existsUnique_freeGSpectrum_hom
    (F : GSpectrum.{w, u, u} 𝒰) (k : D ⟶ F.obj) :
    ∃! ext : freeGSpectrum 𝒰 D ⟶ F,
      toFreeGSpectrum 𝒰 D ≫ ext.hom = k := by
  let S : Spectrum.{u, u} 𝒰.indexingSet := ⟨F.obj.toPrespectrum, F.property⟩
  let d := Prespectrum.descend (Z := S) k.toHom
  have hd := Prespectrum.toSpectrification_descend (Z := S) k.toHom
  have hdx : ∀ P y, d.hom.map P ((Prespectrum.toSpectrification D.toPrespectrum).map P y) =
      k.toHom.map P y := by
    intro P y
    exact congrArg (fun q : D.toPrespectrum ⟶ S.obj => q.map P y) hd
  -- `d` commutes with the action of each `a`, since it does so on the image of `D`.
  have hequiv : ∀ a, freeAct 𝒰 D a ≫
      (ObjectProperty.homMk (twistMap 𝒰 a d.hom) :
        twistSpectrum 𝒰 a (Prespectrum.spectrification D.toPrespectrum) ⟶ twistSpectrum 𝒰 a S) =
      d ≫ (ObjectProperty.homMk (twistHom 𝒰 F.obj a) : S ⟶ twistSpectrum 𝒰 a S) := by
    intro a
    refine Prespectrum.spectrification_hom_ext <| Prespectrum.Hom.ext <| funext fun P =>
      ContinuousMap.ext fun y => ?_
    refine ((congrArg (d.hom.map P) (freeAct_unit 𝒰 D a P y)).trans (hdx P _)).trans ?_
    exact (k.map_act P a y).trans (congrArg (F.obj.act P a) (hdx P y)).symm
  refine ⟨ObjectProperty.homMk ⟨d.hom, fun P a y =>
    congrArg (fun q : Prespectrum.spectrification D.toPrespectrum ⟶ twistSpectrum 𝒰 a S =>
      q.hom.map P y) (hequiv a)⟩, GPrespectrum.Hom.ext (Prespectrum.Hom.ext (funext fun P =>
        ContinuousMap.ext (hdx P))), fun χ hχ => ?_⟩
  have huniq : (ObjectProperty.homMk χ.hom.toHom :
      Prespectrum.spectrification D.toPrespectrum ⟶ S) = d :=
    Prespectrum.spectrification_hom_ext <|
      (congrArg GPrespectrum.Hom.toHom hχ).trans hd.symm
  refine ObjectProperty.hom_ext _ (GPrespectrum.Hom.ext ?_)
  exact congrArg (fun q : Prespectrum.spectrification D.toPrespectrum ⟶ S => q.hom) huniq

end Twist

section SphereSpectrum

variable {H : Type w} [Group H]
  [TopologicalSpace H] [DiscreteTopology H]
variable {X : Type} [NormedAddCommGroup X]
  [InnerProductSpace ℝ X]
variable (𝒲 : GUniverse H X)

/-- The `G`-spectrum generated by the representation spheres `V ↦ S^V`. -/
def sphereGSpectrum :
    GSpectrum.{w, 0, 0} 𝒲 :=
  freeGSpectrum 𝒲 (sphereGPrespectrum 𝒲)

omit [DiscreteTopology H] in
/-- If a continuous `θ : X → ℝ` vanishes outside a ball, then its restriction to `Q - P`, extended
by `0` at infinity, is continuous on `S^{Q-P}`. -/
theorem continuous_extendFun_of_bounded_support
    (P Q : 𝒲.indexingSet) {θ : X → ℝ} (hθ : Continuous θ)
    {R : ℝ} (hvan : ∀ z, R < ‖z‖ → θ z = 0) :
    Continuous (extendFun 𝒲 (0 : ℝ) P Q fun z => θ z) := by
  haveI hfd := finiteDimensional_diff 𝒲 P Q
  refine continuous_iff_continuousAt.2 fun pt => ?_
  induction pt using OnePoint.rec with
  | coe a => exact OnePoint.continuousAt_coe.2 (hθ.comp continuous_subtype_val).continuousAt
  | infty =>
    -- The complement of the closed ball of radius `R` is a neighbourhood of infinity.
    have hfar : ((↑) '' Metric.closedBall (0 : ↥(Q.1 ⊓ P.1ᗮ)) R :
        Set (OnePoint ↥(Q.1 ⊓ P.1ᗮ)))ᶜ ∈ 𝓝 (∞ : OnePoint ↥(Q.1 ⊓ P.1ᗮ)) := by
      refine IsOpen.mem_nhds ?_ infty_notMem_image_coe
      exact isOpen_compl_image_coe.2
        ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hfar] with far hout
    induction far using OnePoint.rec with
    | infty => rfl
    | coe b =>
      exact (hvan b (not_le.1 fun hb => hout ⟨b, mem_closedBall_zero_iff.2 hb, rfl⟩)).symm

/-- The tent function of height `1` and radius `1` centred at `c`: `z ↦ max (1 - ‖z - c‖) 0`. -/
def bump (c z : X) : ℝ :=
  max (1 - ‖z - c‖) 0

/-- The restriction of the bump at `c` to `Pᗮ`, as a point of level `P` of the cofree spectrum
on `(ℝ, 0)`. -/
def bumpPoint (c : X) (P : 𝒲.indexingSet) :
    CofreeLevel 𝒲 (0 : ℝ) P :=
  ⟨fun z => bump c z, fun Q => continuous_extendFun_of_bounded_support 𝒲 P Q
    ((continuous_const.sub
      (continuous_id.sub continuous_const).norm).max continuous_const)
    (R := ‖c‖ + 1) fun z hz => max_eq_right (by
      linarith [norm_le_norm_sub_add z c])⟩

/-- The map from the sphere prespectrum to the cofree spectrum on `ℝ` that sends `x` to the
translated bump `z ↦ max (1 - ‖x + z - c‖) 0`. -/
def sphereBump (c : X) :
    (sphereGPrespectrum 𝒲).toPrespectrum ⟶
      (cofreeGPrespectrum 𝒲 (0 : ℝ)).toPrespectrum where
  map P :=
    ⟨fun s =>
        cofreeShift 𝒲 0 (P := ⟨⊥, bot_mem_indexingSet 𝒲⟩) bot_le
          (bumpPoint 𝒲 c _, sphereToDiff 𝒲 P s),
      (continuous_cofreeShift 𝒲 0 bot_le).comp
        (continuous_const.prodMk (sphereToDiff 𝒲 P).continuous)⟩
  map_base P := cofreeLevel_ext 𝒲 _ fun _ => rfl
  map_structureMap P Q hPQ pt := cofreeLevel_ext 𝒲 _ fun z => by
    obtain ⟨src, dif⟩ := pt
    induction src using OnePoint.rec with
    | infty => induction dif using OnePoint.rec <;> rfl
    | coe m =>
      induction dif using OnePoint.rec with
      | infty => rfl
      | coe n => exact congrArg (bump c) (add_assoc (m : X) n z)

/-- No points of `S^V` are identified by the unit `S^V → L(S)_V`, so each representation sphere
sits inside the sphere spectrum. The bumps tell the points apart.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem injective_sphereGSpectrum_unit (P : 𝒲.indexingSet) :
    Function.Injective
      ((toFreeGSpectrum 𝒲 (sphereGPrespectrum 𝒲)).toHom.map P) := by
  intro s t hst
  let cof : Spectrum.{0, 0} 𝒲.indexingSet :=
    ⟨(cofreeGPrespectrum 𝒲 (0 : ℝ)).toPrespectrum, isSpectrum_cofreeGPrespectrum 𝒲 0⟩
  have hbump : ∀ c : X, (sphereBump 𝒲 c).map P s = (sphereBump 𝒲 c).map P t := by
    intro c
    rw [← Prespectrum.toSpectrification_descend (Z := cof) (sphereBump 𝒲 c)]
    exact congrArg ((Prespectrum.descend (Z := cof) (sphereBump 𝒲 c)).hom.map P) hst
  induction s using OnePoint.rec with
  | infty =>
    induction t using OnePoint.rec with
    | infty => rfl
    | coe n =>
      have hpeak : (0 : ℝ) = bump (n : X) ((n : X) + (0 : ↥P.1ᗮ)) :=
        congrArg (fun k : CofreeLevel 𝒲 (0 : ℝ) P => k.1 0) (hbump n)
      simp [bump] at hpeak
  | coe m =>
    induction t using OnePoint.rec with
    | infty =>
      have hpeak : bump (m : X) ((m : X) + (0 : ↥P.1ᗮ)) = 0 :=
        congrArg (fun k : CofreeLevel 𝒲 (0 : ℝ) P => k.1 0) (hbump m)
      simp [bump] at hpeak
    | coe n =>
      have hpeak : bump (m : X) ((m : X) + (0 : ↥P.1ᗮ)) =
          bump (m : X) ((n : X) + (0 : ↥P.1ᗮ)) :=
        congrArg (fun k : CofreeLevel 𝒲 (0 : ℝ) P => k.1 0) (hbump m)
      simp only [bump, Submodule.coe_zero, add_zero, sub_self, norm_zero, sub_zero] at hpeak
      have hone : (1 : ℝ) = max (1 - ‖(n : X) - m‖) 0 :=
        (max_eq_left (zero_le_one' ℝ)).symm.trans hpeak
      have hdist : ‖(n : X) - m‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖(n : X) - m‖ := (norm_nonneg _).lt_of_ne' hne
        have hlt : max (1 - ‖(n : X) - m‖) 0 < 1 := max_lt (by linarith) zero_lt_one
        exact hlt.ne hone.symm
      exact congrArg OnePoint.some (Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 hdist)).symm)

/-- Every level of the sphere `G`-spectrum has a point other than the base point, namely the image
of `0 ∈ S^V`. -/
theorem sphereGSpectrum_ne_base (P : 𝒲.indexingSet) :
    ∃ y : (sphereGSpectrum 𝒲).obj.space P, y ≠ (sphereGSpectrum 𝒲).obj.base P := by
  refine ⟨(toFreeGSpectrum 𝒲 (sphereGPrespectrum 𝒲)).toHom.map P (OnePoint.some 0), fun e => ?_⟩
  have hb := (toFreeGSpectrum 𝒲 (sphereGPrespectrum 𝒲)).toHom.map_base P
  exact OnePoint.coe_ne_infty (0 : ↥P.1)
    (injective_sphereGSpectrum_unit 𝒲 P (e.trans hb.symm))

/-- A vector `m ∈ P` that is not fixed by `a` gives a point of the sphere `G`-spectrum that is not
fixed by `a` either.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem sphereGSpectrum_act_ne (P : 𝒲.indexingSet) (a : H)
    (m : ↥P.1) (hm : 𝒲.act a m ≠ m) :
    (sphereGSpectrum 𝒲).obj.act P a
        ((toFreeGSpectrum 𝒲 (sphereGPrespectrum 𝒲)).toHom.map P (OnePoint.some m)) ≠
      (toFreeGSpectrum 𝒲 (sphereGPrespectrum 𝒲)).toHom.map P (OnePoint.some m) := by
  intro hfix
  exact hm (congrArg Subtype.val (OnePoint.coe_injective (injective_sphereGSpectrum_unit 𝒲 P
    (((toFreeGSpectrum 𝒲 (sphereGPrespectrum 𝒲)).map_act P a _).trans hfix))))

end SphereSpectrum

/-- Let `ℤˣ` act on `ℝ^∞ ⊕ ℝ^∞_σ` by signs on the second summand. The cofree `G`-spectrum on
`(ℝ, 0)` over this universe has Hausdorff levels, and `-1` acts on it nontrivially.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem exists_t2Space_gSpectrum_act_ne : ∃ F : GSpectrum.{0, 0, 0} signRealUniverse,
    (∀ P, T2Space (F.obj.space P)) ∧
      ∃ (P : signRealUniverse.indexingSet) (a : ℤˣ) (y : F.obj.space P),
        F.obj.act P a y ≠ y := by
  refine ⟨cofreeGSpectrum signRealUniverse (0 : ℝ),
    t2Space_cofreeLevel signRealUniverse 0,
    ⟨⊥, bot_mem_indexingSet _⟩, -1, bumpPoint signRealUniverse signVec _, fun hfix => ?_⟩
  have hnorm : ‖-signVec - signVec‖ = 2 * ‖signVec‖ := by
    have hs : -signVec - signVec = (-2 : ℝ) • signVec := by module
    rw [hs, norm_smul]
    norm_num
  -- Compare the two functions at the vector `-signVec`.
  have hperp : signRealUniverse.act (-1) signVec ∈ (⊥ : Submodule ℝ _)ᗮ := by simp
  have hval := congrArg
    (fun k : CofreeLevel signRealUniverse (0 : ℝ) _ => k.1 ⟨_, hperp⟩) hfix
  change bump signVec
      (signRealUniverse.act (-1)⁻¹ (signRealUniverse.act (-1) signVec)) =
    bump signVec (signRealUniverse.act (-1) signVec) at hval
  rw [inv_neg_one, signRealUniverse_act_signVec] at hval
  rw [map_neg, signRealUniverse_act_signVec, neg_neg] at hval
  simp only [bump, sub_self, norm_zero, sub_zero, hnorm, norm_signVec] at hval
  norm_num at hval

/-- Over `ℝ^∞ ⊕ ℝ^∞_σ` the action on the sphere `G`-spectrum is nontrivial: `-1` moves a point
coming from a sphere that contains the sign representation.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem exists_sphereGSpectrum_act_ne : ∃ (P : signRealUniverse.indexingSet) (a : ℤˣ)
    (y : (sphereGSpectrum signRealUniverse).obj.space P),
    (sphereGSpectrum signRealUniverse).obj.act P a y ≠ y := by
  obtain ⟨K, hfin, hstable, hspan⟩ := signRealUniverse.exists_invariant_le
    (ℝ ∙ signVec) inferInstance
  refine ⟨⟨K, hfin, hstable⟩, -1, _, sphereGSpectrum_act_ne signRealUniverse ⟨K, hfin, hstable⟩
    (-1) ⟨signVec, hspan (Submodule.mem_span_singleton_self _)⟩ ?_⟩
  rw [signRealUniverse_act_signVec]
  intro hneg
  have hinner := congrArg (inner ℝ signVec) hneg
  rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_signVec] at hinner
  norm_num at hinner

/-- Bijectivity of the adjoint structure maps does not make a prespectrum a spectrum, even for the
trivial group acting on `ℝ^∞`.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem exists_bijective_adjoint_not_isSpectrum_realInfty : ∃ Y :
    GPrespectrum.{0, 0, 0} (trivialUniverse Unit),
      (∀ P Q hPQ, Function.Bijective (Y.adjointStructureMap P Q hPQ)) ∧
        ¬ GPrespectrum.IsSpectrum Y := by
  exact exists_bijective_adjoint_not_isSpectrum (trivialUniverse Unit)

end EquivariantSanity
end CoordinateFree
