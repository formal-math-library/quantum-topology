import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Universe
import Canon.HT.Witnesses.AlgebraicTopology.Spectrum.LMS.ChangeOfGroup
import Canon.Lemmas.Topology.OnePointSmash
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section

open CategoryTheory Module CoordinateFree GInnerProductSpace TensorProduct

namespace UniverseSanity

/-- `ℝⁿ` with `⟨x, y⟩ = ∑ xᵢ yᵢ` is a finite-dimensional real inner product space.
Catalogue: ht-def-euclidean-vector-space. -/
theorem euclidean_inner_eq_sum (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)) ∧ inner ℝ x y = ∑ i, x i * y i := by
  refine ⟨inferInstance, ?_⟩
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

/-- A finite-dimensional inner product space with the trivial `G`-action. -/
abbrev triv (G : Type) [Group G] [TopologicalSpace G] (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : GInnerProductSpace.{0, 0} G :=
  { carrier := E, act := 1, continuous_act := fun _ => continuous_const }

/-- `O(1)`, discrete. -/
abbrev O1 := ℝ ≃ₗᵢ[ℝ] ℝ
instance : TopologicalSpace O1 := ⊥
instance : DiscreteTopology O1 := ⟨rfl⟩

/-- The tautological representation of `O(1)` on `ℝ` (the sign representation). -/
abbrev signRep : GInnerProductSpace.{0, 0} O1 :=
  { carrier := ℝ, act := MonoidHom.id _, continuous_act := fun _ => continuous_of_discreteTopology }

variable {G : Type} [Group G] [TopologicalSpace G] {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]

/-- A trivial `V` of the dimension of a pointwise-fixed indexing space `W` lies in `V(U)` (fails if
`V(U)` holds only the indexing subspaces themselves, not spaces isomorphic to them).
Catalogue: ht-not-the-collection-v-u. -/
theorem mem_reps_of_fixed (𝒰 : GUniverse G U) (V : GInnerProductSpace.{0, 0} G)
    (hV : ∀ g x, V.act g x = x) (W : Submodule ℝ U) (hW : W ∈ 𝒰.indexingSet.carrier)
    (hfix : ∀ g, ∀ x ∈ W, 𝒰.act g x = x) (h : finrank ℝ V = finrank ℝ W) : V ∈ 𝒰.reps := by
  have : FiniteDimensional ℝ W := hW.1
  refine ⟨W, hW, (stdOrthonormalBasis ℝ V).equiv (stdOrthonormalBasis ℝ W) (finCongr h),
    fun g x => ?_⟩
  rw [hV, hfix g _ (Subtype.mem _)]

/-- The trivial line `ℝ` lies in `V(U)` for every `G`-universe `U` (fails for an empty `V(U)`
or one that asks `e` to be the identity of a subspace of `U`).
Catalogue: ht-not-the-collection-v-u. -/
theorem triv_real_mem_reps (𝒰 : GUniverse G U) : triv G ℝ ∈ 𝒰.reps := by
  obtain ⟨u, hu, hfix⟩ := 𝒰.exists_fixed
  have hfix' : ∀ g, ∀ x ∈ (ℝ ∙ u), 𝒰.act g x = x := by
    intro g x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul, hfix]
  refine mem_reps_of_fixed 𝒰 _ (fun _ _ => rfl) (ℝ ∙ u)
    ⟨inferInstance, fun g x hx => by rw [hfix' g x hx]; exact hx⟩ hfix' ?_
  rw [finrank_span_singleton hu]
  exact Module.finrank_self ℝ

/-- In a `G`-trivial universe the sign representation of `O(1)` is not in `V(U)` (fails if the
isometry to the indexing space need not be equivariant).
Catalogue: ht-not-the-collection-v-u. -/
theorem signRep_not_mem_reps (𝒰 : GUniverse O1 U) (h : 𝒰.IsTrivial) : signRep ∉ 𝒰.reps := by
  rintro ⟨W, -, e, he⟩
  have h1 := he (LinearIsometryEquiv.neg ℝ) 1
  rw [h] at h1
  have : (-1 : ℝ) = 1 := e.injective (Subtype.ext h1)
  norm_num at this

/-- A cofinal subcollection has a member of positive dimension: it receives the trivial line
(fails if cofinality is reversed, `𝒲 → V(U)`).
Catalogue: ht-def-cofinal-subcollection-for-indexing. -/
theorem exists_pos_finrank (𝒰 : GUniverse G U) (𝒲 : 𝒰.CofinalSubcollection.{0, 0, 0}) :
    ∃ W ∈ 𝒲.carrier, 0 < finrank ℝ W := by
  obtain ⟨W, hW, f, -⟩ := 𝒲.cofinal _ (triv_real_mem_reps 𝒰)
  refine ⟨W, hW, ?_⟩
  have := LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) f.injective
  have h1 : finrank ℝ (triv G ℝ) = 1 := Module.finrank_self ℝ
  omega

/-- For `V ∈ 𝒲` some member of `𝒲` has dimension `2 dim V` (fails if the sum `i(V) + j(V)` is
not required orthogonal).
Catalogue: ht-def-cofinal-subcollection-for-indexing. -/
theorem exists_finrank_two_mul (𝒰 : GUniverse G U) (𝒲 : 𝒰.CofinalSubcollection.{0, 0, 0})
    (V : GInnerProductSpace.{0, 0} G) (hV : V ∈ 𝒲.carrier) :
    ∃ X ∈ 𝒲.carrier, finrank ℝ X = 2 * finrank ℝ V := by
  obtain ⟨X, hX, i, j, -, -, horth, hspan⟩ := 𝒲.exists_sum V hV V hV
  refine ⟨X, hX, ?_⟩
  have hinf : LinearMap.range i.toLinearMap ⊓ LinearMap.range j.toLinearMap = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨ha, hb⟩ := Submodule.mem_inf.1 hx
    obtain ⟨a, rfl⟩ := LinearMap.mem_range.1 ha
    obtain ⟨b, hb⟩ := LinearMap.mem_range.1 hb
    have h := horth a b
    rw [show j b = i a from hb] at h
    exact (Submodule.mem_bot ℝ).2 (inner_self_eq_zero.1 h)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range i.toLinearMap)
    (LinearMap.range j.toLinearMap)
  rw [hspan, hinf, finrank_bot, finrank_top, LinearMap.finrank_range_of_inj (f := i.toLinearMap)
    i.injective, LinearMap.finrank_range_of_inj (f := j.toLinearMap) j.injective] at h1
  omega

/-- The library's `𝒰.subRep S hS` lies in `V(U)`. -/
theorem subRep_mem_reps (𝒰 : GUniverse G U) (S : Submodule ℝ U)
    (hS : S ∈ 𝒰.indexingSet.carrier) : 𝒰.subRep S hS ∈ 𝒰.reps :=
  ⟨S, hS, LinearIsometryEquiv.refl ℝ S, fun _ _ => rfl⟩

/-- `ℝ^∞`: the span of the standard basis vectors `eₙ` of `ℓ²(ℕ)`. -/
abbrev rInfty : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))

theorem orthonormal_lpSingle : Orthonormal ℝ fun n : ℕ => lp.single 2 n (1 : ℝ) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem isUniverse_rInfty : IsUniverse rInfty :=
  ⟨(rank_span orthonormal_lpSingle.linearIndependent).trans
    ((Cardinal.mk_range_eq _ orthonormal_lpSingle.linearIndependent.injective).trans
      Cardinal.mk_nat)⟩

/-- In a universe a finite-dimensional space embeds isometrically into `Wᗮ`, `W` finite-dim. -/
theorem exists_isometry_perp {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [IsUniverse U] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (W : Submodule ℝ U) [FiniteDimensional ℝ W] : ∃ f : V →ₗᵢ[ℝ] U, ∀ v, f v ∈ Wᗮ := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hc : IsCompl W Wᗮ := Submodule.isCompl_orthogonal W
  have hr := Submodule.rank_sup_add_rank_inf_eq W Wᗮ
  rw [hc.sup_eq_top, hc.inf_eq_bot, rank_top, rank_bot, add_zero,
    IsUniverse.rank_eq_aleph0 (U := U)] at hr
  have hperp : (finrank ℝ V : Cardinal) ≤ Module.rank ℝ Wᗮ := by
    by_contra h
    exact (Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 ℝ W)
      ((not_le.1 h).trans Cardinal.natCast_lt_aleph0)).ne hr.symm
  obtain ⟨s, hs, hli⟩ := le_rank_iff_exists_linearIndependent_finset.1 hperp
  have hS : finrank ℝ (Submodule.span ℝ (s : Set Wᗮ)) = finrank ℝ V := by
    rw [finrank_span_finset_eq_card hli, hs]
  let e : V ≃ₗᵢ[ℝ] Submodule.span ℝ (s : Set Wᗮ) := (stdOrthonormalBasis ℝ V).repr.trans
    ((stdOrthonormalBasis ℝ (Submodule.span ℝ (s : Set Wᗮ))).reindex (finCongr hS)).repr.symm
  exact ⟨Wᗮ.subtypeₗᵢ.comp ((Submodule.span ℝ (s : Set Wᗮ)).subtypeₗᵢ.comp e.toLinearIsometry),
    fun v => ((e v : Submodule.span ℝ (s : Set Wᗮ)) : Wᗮ).2⟩

/-- `ℝ^∞` with the trivial action of `G`: the `G`-trivial universe. -/
def trivU (G : Type) [Group G] [TopologicalSpace G] : GUniverse G rInfty where
  act := 1
  continuous_act _ := continuous_const
  isUniverse := isUniverse_rInfty
  exists_invariant_le W hW := ⟨W, hW, fun _ _ hv => hv, le_rfl⟩
  exists_fixed := ⟨⟨lp.single 2 0 1, Submodule.subset_span (Set.mem_range_self 0)⟩,
    fun h => orthonormal_lpSingle.ne_zero 0 (congrArg Subtype.val h), fun _ => rfl⟩
  exists_copy V W hV hW _ :=
    let ⟨f, hf⟩ := @exists_isometry_perp _ _ _ isUniverse_rInfty V _ _ hV W hW
    ⟨f, fun _ v v' h => show f v' = f v from congrArg f (Subtype.ext h), hf⟩

/-- `V(ℝ^∞)` for the trivial `O(1)`-universe `ℝ^∞ ⊆ ℓ²(ℕ)` (LMS's trivial universe), as a cofinal
subcollection of itself: members of every finite dimension. `G`-trivial, so every equivariance
clause is vacuous. -/
abbrev trivCofinal : (trivU O1).CofinalSubcollection.{0, 0, 0} := (trivU O1).repsCofinal

/-- `V(U)` contains the non-trivial representations of `U`: a vector moved by `g` gives a member of
`V(U)` on which `g` acts non-trivially (fails for a `V(U)` of trivial representations only).
Catalogue: ht-not-the-collection-v-u. -/
theorem exists_mem_reps_act_ne (𝒰 : GUniverse G U) {g : G} {u : U} (h : 𝒰.act g u ≠ u) :
    ∃ V ∈ 𝒰.reps.{0, 0, 0}, ∃ x : V, V.act g x ≠ x := by
  obtain ⟨S, hS1, hS2, hle⟩ := 𝒰.exists_invariant_le (ℝ ∙ u) inferInstance
  refine ⟨𝒰.subRep S ⟨hS1, hS2⟩, ⟨S, ⟨hS1, hS2⟩, LinearIsometryEquiv.refl ℝ S, fun _ _ => rfl⟩,
    ⟨u, hle (Submodule.mem_span_singleton_self u)⟩, fun h' => h ?_⟩
  exact congrArg Subtype.val h'

/-- The members of `V(U)` of even dimension form a cofinal subcollection, and a proper one: the
trivial line is not among them. Each `V` lies in a member `V ⊕ V`. -/
theorem exists_proper_cofinalSubcollection (𝒰 : GUniverse G U) :
    ∃ 𝒲 : 𝒰.CofinalSubcollection.{0, 0, 0},
      triv G ℝ ∈ 𝒰.reps ∧ triv G ℝ ∉ 𝒲.carrier := by
  have hsum : ∀ V ∈ 𝒰.reps, ∀ W ∈ 𝒰.reps, ∃ X ∈ 𝒰.reps.{0, 0, 0},
      ∃ (i : V →ₗᵢ[ℝ] X) (j : W →ₗᵢ[ℝ] X), IsEquivariant V X i ∧ IsEquivariant W X j ∧
        (∀ x y, inner ℝ (i x) (j y) = 0) ∧
        LinearMap.range i.toLinearMap ⊔ LinearMap.range j.toLinearMap = ⊤ ∧
        finrank ℝ X = finrank ℝ V + finrank ℝ W := by
    intro V hV W hW
    obtain ⟨X, hX, i, j, hi, hj, ho, hr⟩ := 𝒰.repsCofinal.exists_sum V hV W hW
    refine ⟨X, hX, i, j, hi, hj, ho, hr, ?_⟩
    have hd : Disjoint (LinearMap.range i.toLinearMap) (LinearMap.range j.toLinearMap) := by
      refine Submodule.disjoint_def.2 fun x hxi hxj => ?_
      obtain ⟨v, rfl⟩ := hxi
      obtain ⟨w, hw⟩ := hxj
      have := ho v w
      rw [show j w = i v from hw, inner_self_eq_zero] at this
      exact this
    have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range i.toLinearMap)
      (LinearMap.range j.toLinearMap)
    rw [hr, finrank_top, hd.eq_bot, finrank_bot, add_zero,
      LinearMap.finrank_range_of_inj i.injective, LinearMap.finrank_range_of_inj j.injective]
      at this
    exact this
  obtain ⟨Z, hZ, hZ0⟩ := 𝒰.repsCofinal.{0, 0}.exists_zero
  refine ⟨{ carrier := {V | V ∈ 𝒰.reps ∧ Even (finrank ℝ V)}
            subset_reps := fun V hV => hV.1
            exists_zero := ⟨Z, ⟨hZ, hZ0 ▸ Even.zero⟩, hZ0⟩
            exists_sum := fun V hV W hW => ?_
            cofinal := fun V hV => ?_ }, triv_real_mem_reps 𝒰, fun h => ?_⟩
  · obtain ⟨X, hX, i, j, hi, hj, ho, hr, hd⟩ := hsum V hV.1 W hW.1
    exact ⟨X, ⟨hX, hd ▸ hV.2.add hW.2⟩, i, j, hi, hj, ho, hr⟩
  · obtain ⟨X, hX, i, -, hi, -, -, -, hd⟩ := hsum V hV V hV
    exact ⟨X, ⟨hX, ⟨_, hd⟩⟩, i, hi⟩
  · have h1 : Even (finrank ℝ ℝ) := h.2
    rw [Module.finrank_self] at h1
    exact Nat.not_even_one h1

/-- The members of `repsCofinal` are all of `V(U)`, abstract copies included: the trivial line is
one of them, and a space equivariantly isometric to a member is a member. -/
theorem repsCofinal_carrier_closed (𝒰 : GUniverse G U) :
    triv G ℝ ∈ 𝒰.repsCofinal.carrier ∧
      ∀ (V W : GInnerProductSpace.{0, 0} G) (e : V ≃ₗᵢ[ℝ] W), IsEquivariant V W e →
        W ∈ 𝒰.repsCofinal.carrier → V ∈ 𝒰.repsCofinal.carrier := by
  refine ⟨triv_real_mem_reps 𝒰, fun V W e he hW => ?_⟩
  obtain ⟨S, hS, f, hf⟩ := hW
  exact ⟨S, hS, e.trans f, fun g x => show (f (e (V.act g x)) : U) = 𝒰.act g (f (e x)) by
    rw [he g x, hf g]⟩

/-- A vector of `U` moved by `g` forces, in every cofinal `𝒲`, a member on which `g` acts
non-trivially (fails if cofinality does not ask the embedding `V → W` to be `G`-equivariant:
`𝒲` could then hold trivial representations only; fails for reversed cofinality).
Catalogue: ht-def-cofinal-subcollection-for-indexing. -/
theorem exists_act_ne_of_cofinal (𝒰 : GUniverse G U) (𝒲 : 𝒰.CofinalSubcollection.{0, 0, 0})
    {g : G} {u : U} (h : 𝒰.act g u ≠ u) : ∃ W ∈ 𝒲.carrier, ∃ y : W, W.act g y ≠ y := by
  obtain ⟨V, hV, x, hx⟩ := exists_mem_reps_act_ne 𝒰 h
  obtain ⟨W, hW, f, hf⟩ := 𝒲.cofinal V hV
  exact ⟨W, hW, f x, fun h' => hx (f.injective ((hf g x).trans h'))⟩

open HT.Witnesses.AlgebraicTopology.Spectrum.LMS.ChangeOfGroup in
/-- `V(ℝ^∞ ⊕ (ℝ^∞)^σ)` for the complete `ℤˣ`-universe `signRealUniverse` (the LMS change-of-group
witness), as a cofinal subcollection of itself: it contains the sign line, so its equivariance
clauses are not vacuous. -/
abbrev signCofinal : signRealUniverse.CofinalSubcollection.{0, 0, 0} :=
  signRealUniverse.repsCofinal

open HT.Witnesses.AlgebraicTopology.Spectrum.LMS.ChangeOfGroup in
/-- `-1 ∈ ℤˣ` acts non-trivially on some member of `signCofinal`: it moves `(0, e₀)` of
`ℝ^∞ ⊕ (ℝ^∞)^σ`, so some member carries the sign action (fails for a model on which `ℤˣ` acts
trivially, where every equivariance clause of `CofinalSubcollection` is vacuous).
Catalogue: ht-def-cofinal-subcollection-for-indexing. -/
theorem signCofinal_act_ne :
    ∃ W ∈ signCofinal.carrier, ∃ y : W, W.act (-1 : ℤˣ) y ≠ y := by
  refine exists_act_ne_of_cofinal signRealUniverse signCofinal
    (g := (-1 : ℤˣ)) (u := WithLp.toLp 2 (0, basisZero)) fun h => basisZero_ne_zero ?_
  have h2 := congrArg WithLp.snd h
  change (signAct (-1 : ℤˣ) _).snd = _ at h2
  rw [signAct_snd] at h2
  have h3 : (2 : ℝ) • basisZero = 0 := by
    have : ((((-1 : ℤˣ) : ℤ) : ℝ)) = -1 := by norm_num
    rw [this, neg_one_smul] at h2
    change -basisZero = basisZero at h2
    rw [two_smul]; nth_rewrite 1 [← h2]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

/-- In a `G`-trivial universe every member of `V(U)` carries the trivial action (fails if `V(U)`
forgets the action of its members).
Catalogue: ht-not-the-collection-v-u. -/
theorem act_eq_of_mem_reps (𝒰 : GUniverse G U) (h : 𝒰.IsTrivial) {V : GInnerProductSpace.{0, 0} G}
    (hV : V ∈ 𝒰.reps) (g : G) (x : V) : V.act g x = x := by
  obtain ⟨W, -, e, he⟩ := hV
  exact e.injective (Subtype.ext ((he g x).trans (h g _)))

/-- A `G`-trivial universe is closed under tensor products.
Catalogue: ht-def-universe-closed-under-tensor-products. -/
theorem isTensorClosed_of_isTrivial (𝒰 : GUniverse G U) (h : 𝒰.IsTrivial) :
    𝒰.IsTensorClosed.{0, 0, 0} := by
  intro V hV W hW
  have := 𝒰.isUniverse
  obtain ⟨s, hs, hli⟩ := le_rank_iff_exists_linearIndependent_finset.1
    (show (finrank ℝ (V ⊗[ℝ] W) : Cardinal) ≤ Module.rank ℝ U by
      rw [IsUniverse.rank_eq_aleph0]; exact Cardinal.natCast_lt_aleph0.le)
  refine ⟨triv G (V ⊗[ℝ] W), mem_reps_of_fixed 𝒰 _ (fun _ _ => rfl) (Submodule.span ℝ (s : Set U))
    ⟨inferInstance, fun g x hx => by rw [h]; exact hx⟩ (fun g x _ => h g x) ?_,
    LinearIsometryEquiv.refl ℝ _, fun g v w => ?_⟩
  · rw [finrank_span_finset_eq_card (linearIndependent_subtype_iff.1 hli), hs]
  · show V.act g v ⊗ₜ W.act g w = v ⊗ₜ w
    rw [act_eq_of_mem_reps 𝒰 h hV, act_eq_of_mem_reps 𝒰 h hW]

/-- Under tensor closure characters multiply: some `X ∈ V(U)` of dimension `dim V · dim W` has
`tr(g|X) = tr(g|V) tr(g|W)` for every `g` (false for the weakening without equivariance of `e`: the
circle on `ℝ^∞ ⊕ ρ₁^∞` has every dimension in `V(U)` but no `ρ₁ ⊗ ρ₁`).
Catalogue: ht-def-universe-closed-under-tensor-products. -/
theorem exists_trace_mul_of_isTensorClosed (𝒰 : GUniverse G U) (h : 𝒰.IsTensorClosed.{0, 0, 0})
    {V W : GInnerProductSpace.{0, 0} G} (hV : V ∈ 𝒰.reps) (hW : W ∈ 𝒰.reps) :
    ∃ X ∈ 𝒰.reps.{0, 0, 0}, finrank ℝ X = finrank ℝ V * finrank ℝ W ∧ ∀ g : G,
      LinearMap.trace ℝ X (X.act g).toLinearEquiv.toLinearMap =
        LinearMap.trace ℝ V (V.act g).toLinearEquiv.toLinearMap *
          LinearMap.trace ℝ W (W.act g).toLinearEquiv.toLinearMap := by
  obtain ⟨X, hX, e, he⟩ := h V hV W hW
  refine ⟨X, hX, ?_, fun g => ?_⟩
  · rw [← e.toLinearEquiv.finrank_eq, Module.finrank_tensorProduct]
  · have hc : (X.act g).toLinearEquiv.toLinearMap = e.toLinearEquiv.conj (TensorProduct.map
        (V.act g).toLinearEquiv.toLinearMap (W.act g).toLinearEquiv.toLinearMap) := by
      refine LinearMap.ext fun x => ?_
      obtain ⟨t, rfl⟩ := e.surjective x
      rw [LinearEquiv.conj_apply_apply]
      change X.act g (e t) = e (TensorProduct.map (V.act g).toLinearEquiv.toLinearMap
        (W.act g).toLinearEquiv.toLinearMap (e.symm (e t)))
      rw [LinearIsometryEquiv.symm_apply_apply]
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul v w => exact (he g v w).symm
      | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
    rw [hc, LinearMap.trace_conj', LinearMap.trace_tensorProduct']

/-- The arrows of `I_G^𝒱` fixed by conjugation are exactly the `G`-isometries: `GI = (I_G)^G`
(fails for a trivial action on arrows, under which every isometry is fixed, or a one-sided action).
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
theorem smul_eq_self_iff {𝒱 : Set (GInnerProductSpace.{0, 0} G)} {V W : GIsoCat 𝒱}
    (f : V.obj ≃ₗᵢ[ℝ] W.obj) :
    (∀ g : G, g • (show V ⟶ W from f) = f) ↔ IsEquivariant V.obj W.obj f := by
  constructor
  · intro hf g x
    have h : W.obj.act g (f (V.obj.act g⁻¹ (V.obj.act g x))) = f (V.obj.act g x) :=
      congrArg (fun e : V.obj ≃ₗᵢ[ℝ] W.obj => e (V.obj.act g x)) (hf g)
    simp only [map_inv, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply] at h
    exact h.symm
  · intro hf g
    apply LinearIsometryEquiv.ext
    intro x
    change W.obj.act g (f (V.obj.act g⁻¹ x)) = f x
    rw [← hf g]
    simp only [map_inv, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply]

/-- `J_G` on all trivial representations of the trivial group. -/
abbrev 𝒱u : Set (GInnerProductSpace.{0, 0} PUnit) := Set.univ
/-- `ℝ` in `J`. -/
abbrev jR : GThomCat 𝒱u := ⟨triv PUnit ℝ, trivial⟩
/-- `ℝ²` in `J`. -/
abbrev jR2 : GThomCat 𝒱u := ⟨triv PUnit (EuclideanSpace ℝ (Fin 2)), trivial⟩
/-- `0` in `J`. -/
abbrev j0 : GThomCat 𝒱u := ⟨triv PUnit (⊥ : Submodule ℝ ℝ), trivial⟩

/-- `J(ℝ², ℝ)` is a single point: `I(ℝ², ℝ) = ∅`, the Thom space of the empty bundle.
Catalogue: ht-def-the-category-j-g-of-thom-g-spaces. -/
theorem subsingleton_hom_R2_R : Subsingleton (jR2 ⟶ jR) := by
  have he : IsEmpty (OrthogonalComplementBundle jR2.obj.carrier jR.obj.carrier) := ⟨fun p => by
    let f : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] ℝ := ⟨p.1.1.toLinearMap, p.2.1⟩
    have := LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) f.injective
    simp at this⟩
  refine ⟨fun (a b : OnePoint (OrthogonalComplementBundle jR2.obj.carrier jR.obj.carrier)) => ?_⟩
  induction a using OnePoint.rec with
  | infty =>
    induction b using OnePoint.rec with
    | infty => rfl
    | coe b => exact (he.false b).elim
  | coe a => exact (he.false a).elim

/-- In `E(ℝ, ℝ)` the vector is `0`: `x ⊥ f(ℝ) = ℝ`, so `J(ℝ, ℝ) = I(ℝ, ℝ)₊` (fails if `x` is not
required orthogonal to `f(V)`, i.e. for `E(V, V') = I(V, V') × V'`).
Catalogue: ht-def-the-category-j-g-of-thom-g-spaces. -/
theorem vec_eq_zero_R_R (p : OrthogonalComplementBundle jR.obj.carrier jR.obj.carrier) :
    p.1.2 = 0 := by
  have h : inner ℝ (p.1.1 (1 : ℝ)) p.1.2 = 0 := p.2.2 1
  have h1 : p.1.1 (1 : ℝ) ≠ 0 := by
    intro h0
    have := p.2.1 (1 : ℝ)
    rw [h0] at this
    simp at this
  rw [RCLike.inner_apply, conj_trivial] at h
  exact (mul_eq_zero.1 h).resolve_right h1

/-- The basepoint `∞` of `J(0, ℝ) ≅ S¹` is not isolated (a Thom space; fails for the disjoint
basepoint `E(V, V') ⊔ *`).
Catalogue: ht-def-the-category-j-g-of-thom-g-spaces. -/
theorem not_isOpen_singleton_infty : ¬ IsOpen ({OnePoint.infty} : Set (j0 ⟶ jR)) := by
  intro h
  have hc := ((OnePoint.isOpen_iff_of_mem (Set.mem_singleton _)).1 h).2
  have hc' : IsCompact
      (Set.univ : Set (OrthogonalComplementBundle j0.obj.carrier jR.obj.carrier)) := by
    convert hc using 1
    ext p
    simp
  have hcont : Continuous fun p : OrthogonalComplementBundle j0.obj.carrier jR.obj.carrier =>
      (p.1.2 : ℝ) :=
    continuous_snd.comp continuous_subtype_val
  have himg := hc'.image hcont
  have hsurj : (fun p : OrthogonalComplementBundle j0.obj.carrier jR.obj.carrier => (p.1.2 : ℝ)) ''
      Set.univ = Set.univ := by
    refine Set.eq_univ_of_forall fun y =>
      ⟨⟨((⊥ : Submodule ℝ ℝ).subtypeₗᵢ.toContinuousLinearMap, y), fun _ => rfl, fun x => ?_⟩,
        trivial, rfl⟩
    show inner ℝ (x : ℝ) y = 0
    rw [(Submodule.mem_bot ℝ).1 x.2, inner_zero_left]
  rw [hsurj] at himg
  exact noncompact_univ ℝ himg

/-- `ℝ` with the trivial `O(1)`-action. -/
abbrev trivR : GInnerProductSpace.{0, 0} O1 := triv O1 ℝ
/-- The collection `{ℝ, ℝ^σ}`. -/
abbrev 𝒱σ : Set (GInnerProductSpace.{0, 0} O1) := {trivR, signRep}
/-- `ℝ` in `I_G^{ℝ, ℝ^σ}`. -/
abbrev iT : GIsoCat 𝒱σ := ⟨trivR, Set.mem_insert _ _⟩
/-- `ℝ^σ` in `I_G^{ℝ, ℝ^σ}`. -/
abbrev iσ : GIsoCat 𝒱σ := ⟨signRep, Set.mem_insert_of_mem _ rfl⟩
/-- `ℝ` in `J_G^{ℝ, ℝ^σ}`. -/
abbrev jT : GThomCat 𝒱σ := ⟨trivR, Set.mem_insert _ _⟩
/-- `ℝ^σ` in `J_G^{ℝ, ℝ^σ}`. -/
abbrev jσ : GThomCat 𝒱σ := ⟨signRep, Set.mem_insert_of_mem _ rfl⟩
/-- The point `(id, 0)` of `J(ℝ, ℝ^σ)`. -/
abbrev thomId : jT ⟶ jσ :=
  OnePoint.some ⟨(ContinuousLinearMap.id ℝ ℝ, 0), fun _ => rfl, fun _ => inner_zero_right _⟩

/-- `-1 ∈ O(1)` moves the point `(id, 0)` of `J(ℝ, ℝ^σ)`: `(-1) · (id, 0) = (-id, 0)` (fails for
the trivial action on `J(V, V')`).
Catalogue: ht-def-the-category-j-g-of-thom-g-spaces. -/
theorem neg_smul_thomId_ne : (LinearIsometryEquiv.neg ℝ : O1) • thomId ≠ thomId := by
  intro h
  have := congrArg (fun p : OrthogonalComplementBundle ℝ ℝ => p.1.1 1) (OnePoint.coe_injective h)
  change -(1 : ℝ) = 1 at this
  norm_num at this

/-- The arrows of `I_G^𝒱` are all linear isometries, equivariant or not: the identity of `ℝ` is an
arrow `ℝ ⟶ ℝ^σ` that no choice makes equivariant, and `-1 ∈ O(1)` moves it to `-id`. -/
theorem hom_not_equivariant :
    ∃ f : iT ⟶ iσ,
      ¬ IsEquivariant iT.obj iσ.obj (show iT.obj ≃ₗᵢ[ℝ] iσ.obj from f) ∧
        (LinearIsometryEquiv.neg ℝ : O1) • f ≠ f := by
  refine ⟨LinearIsometryEquiv.refl ℝ ℝ, fun h => ?_, fun h => ?_⟩
  · have h1 := h (LinearIsometryEquiv.neg ℝ : O1) (1 : ℝ)
    change (1 : ℝ) = -1 at h1
    norm_num at h1
  · have h1 := congrArg (fun k : ℝ ≃ₗᵢ[ℝ] ℝ => k 1) h
    change -(1 : ℝ) = 1 at h1
    norm_num at h1

/-- `S^0 = S^{0}` has exactly two points, `0` and `∞` (fails for `S^V = V` without the point at
infinity, or for an unreduced suspension).
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
theorem sphere_zero_two_points :
    ∃ x y : ((GIsoCat.sphereFunctor 𝒱u).obj
        ⟨triv PUnit (⊥ : Submodule ℝ ℝ), trivial⟩).obj.right.obj.V,
      x ≠ y ∧ ∀ z, z = x ∨ z = y := by
  refine ⟨((0 : (⊥ : Submodule ℝ ℝ)) : OnePoint (⊥ : Submodule ℝ ℝ)), OnePoint.infty,
    OnePoint.coe_ne_infty _, fun z => ?_⟩
  induction (z : OnePoint (⊥ : Submodule ℝ ℝ)) using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe z => exact Or.inl (congrArg OnePoint.some (Subtype.ext ((Submodule.mem_bot ℝ).1 z.2)))

/-- `-1 ∈ O(1)` acts on `S^{ℝ^σ}` by `x ↦ -x`, fixing `∞` (fails for the trivial action on `S^V`
or the inverse action).
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
theorem sphere_sign_act (x : ℝ) :
    ContAction.Based.act ((GIsoCat.sphereFunctor 𝒱σ).obj iσ).obj (LinearIsometryEquiv.neg ℝ)
        ((x : ℝ) : OnePoint ℝ) = ((-x : ℝ) : OnePoint ℝ) ∧
      ContAction.Based.act ((GIsoCat.sphereFunctor 𝒱σ).obj iσ).obj (LinearIsometryEquiv.neg ℝ)
        (OnePoint.infty : OnePoint ℝ) = OnePoint.infty :=
  ⟨rfl, rfl⟩

/-- `S^V` is based at `∞` (fails for `S^V` based at `0`).
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
theorem sphere_pt_eq_infty (V : GIsoCat 𝒱σ) :
    ContAction.Based.pt ((GIsoCat.sphereFunctor 𝒱σ).obj V).obj =
      (OnePoint.infty : OnePoint V.obj.carrier) :=
  rfl

/-- `S^V` is compact (fails for `V` with a disjoint basepoint, or for `V` alone).
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
theorem sphere_compactSpace (V : GIsoCat 𝒱σ) :
    CompactSpace ((GIsoCat.sphereFunctor 𝒱σ).obj V).obj.right.obj.V :=
  inferInstanceAs (CompactSpace (OnePoint V.obj.carrier))

/-- `I_G^𝒱 → J_G^𝒱`, `f ↦ (f, 0)`, is faithful (fails for a functor that forgets the isometry,
e.g. one sending every arrow to the basepoint `∞`).
Catalogue: ht-def-the-category-j-g-of-thom-g-spaces. -/
theorem toGThomCat_faithful (𝒱 : Set (GInnerProductSpace.{0, 0} G)) :
    (GIsoCat.toGThomCat 𝒱).Faithful :=
  ⟨fun {V W} _ _ h => LinearIsometryEquiv.ext fun x =>
    congrArg (fun p : OrthogonalComplementBundle V.obj.carrier W.obj.carrier => p.1.1 x)
      (OnePoint.coe_injective h)⟩

/-- `I_G^𝒱 → J_G^𝒱` commutes with the conjugation actions: `(g f g⁻¹, 0) = g · (f, 0)` (fails if
the actions on `I_G` and `J_G` conjugate on different sides, or if `J_G` does not move the vector).
Catalogue: ht-def-the-category-j-g-of-thom-g-spaces. -/
theorem toGThomCat_map_smul {𝒱 : Set (GInnerProductSpace.{0, 0} G)} {V W : GIsoCat 𝒱} (g : G)
    (f : V ⟶ W) : (GIsoCat.toGThomCat 𝒱).map (g • f) = g • (GIsoCat.toGThomCat 𝒱).map f := by
  refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun _ => rfl) ?_))
  change (0 : W.obj.carrier) = W.obj.act g 0
  rw [map_zero]

/-- The identity orthogonal space `V ↦ V`. -/
def forgetY : EuclideanSpaceCat.{0} ⥤ TopCat.{0} where
  obj V := TopCat.of V
  map {V W} (f : V →ₗᵢ[ℝ] W) := TopCat.ofHom ⟨f, f.continuous⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `forgetY` is continuous on `L(V, W) × V` (fails for the indiscrete topology on `L(V, W)`).
Catalogue: ht-con-induced-g-action-on-the-value-of-an-orthogonal-space-at-a-re. -/
theorem continuous_forgetY (V W : EuclideanSpaceCat.{0}) :
    Continuous fun p : (V ⟶ W) × forgetY.obj V => forgetY.map p.1 p.2 :=
  have h : @Continuous (V ⟶ W) (V →L[ℝ] W) _ _ fun f => LinearIsometry.toContinuousLinearMap f :=
    continuous_induced_dom
  isBoundedBilinearMap_apply.continuous.comp (h.prodMap continuous_id)

/-- For `Y = id` the induced action of `O(1)` on `Y(ℝ) = ℝ` is the sign action: `-1` acts by `-x`
(fails for the trivial action on `Y(V)`).
Catalogue: ht-con-induced-g-action-on-the-value-of-an-orthogonal-space-at-a-re. -/
theorem evalAction_forgetY_neg (x : ℝ) :
    TopCat.Hom.hom ((evalAction forgetY continuous_forgetY signRep).obj.ρ
      (LinearIsometryEquiv.neg ℝ)) x = -x := rfl

/-- For a `G`-isometry `φ : V → W`, `Y(φ) : Y(V) → Y(W)` is `G`-equivariant (fails for an action
on `Y(V)` not given by `Y(g)`, e.g. `Y(g⁻¹)` or a fixed automorphism).
Catalogue: ht-con-induced-g-action-on-the-value-of-an-orthogonal-space-at-a-re. -/
theorem evalAction_map_equivariant (Y : EuclideanSpaceCat.{0} ⥤ TopCat.{0})
    (hY : ∀ V W, Continuous fun p : (V ⟶ W) × Y.obj V => Y.map p.1 p.2)
    (V W : GInnerProductSpace.{0, 0} G) (φ : V →ₗᵢ[ℝ] W) (hφ : IsEquivariant V W φ) (g : G)
    (y : Y.obj V.toEuclideanSpaceCat) :
    Y.map (show V.toEuclideanSpaceCat ⟶ W.toEuclideanSpaceCat from φ)
        (TopCat.Hom.hom ((evalAction Y hY V).obj.ρ g) y) =
      TopCat.Hom.hom ((evalAction Y hY W).obj.ρ g)
        (Y.map (show V.toEuclideanSpaceCat ⟶ W.toEuclideanSpaceCat from φ) y) := by
  have hc : (show V.toEuclideanSpaceCat ⟶ V.toEuclideanSpaceCat from
      (V.act g).toLinearIsometry) ≫ (show V.toEuclideanSpaceCat ⟶ W.toEuclideanSpaceCat
        from φ) = (show V.toEuclideanSpaceCat ⟶ W.toEuclideanSpaceCat from φ) ≫
      (show W.toEuclideanSpaceCat ⟶ W.toEuclideanSpaceCat from
        (W.act g).toLinearIsometry) :=
    LinearIsometry.ext fun x => hφ g x
  have := congrArg (fun k => TopCat.Hom.hom (Y.map k) y) hc
  simp only [Functor.map_comp, TopCat.hom_comp, ContinuousMap.comp_apply] at this
  exact this

/-- The braiding of `I_G^𝒲` sends the first summand of `V ⊕ W` to the second summand of `W ⊕ V`
(fails for a braiding that is the identity on summands, or an unchosen sum).
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
theorem braiding_inl (𝒰 : GUniverse G U) (𝒲 : 𝒰.CofinalSubcollection.{0, 0, 0})
    (X Y : GIsoCat 𝒲.carrier) (x : X.obj) :
    letI := GIsoCat.monoidalCategory 𝒲
    letI := GIsoCat.symmetricCategory 𝒲
    (show (𝒲.sum X Y).obj ≃ₗᵢ[ℝ] (𝒲.sum Y X).obj from (β_ X Y).hom) (𝒲.inl X Y x) =
      𝒲.inr Y X x :=
  (𝒲.chosenSum X Y).isOrthSum.equiv_inl (𝒲.chosenSum Y X).isOrthSum.symm x

/-- The braiding of `V ⊕ V` is not the identity when `V ≠ 0` (the summands are orthogonal).
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
theorem braiding_self_ne_id (𝒰 : GUniverse G U) (𝒲 : 𝒰.CofinalSubcollection.{0, 0, 0})
    (X : GIsoCat 𝒲.carrier) [Nontrivial X.obj] :
    letI := GIsoCat.monoidalCategory 𝒲
    letI := GIsoCat.symmetricCategory 𝒲
    (β_ X X).hom ≠ 𝟙 _ := by
  letI := GIsoCat.monoidalCategory 𝒲
  letI := GIsoCat.symmetricCategory 𝒲
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : X.obj)
  have h1 : 𝒲.inr X X x = 𝒲.inl X X x := by
    have := congrArg (fun f : (𝒲.sum X X).obj ≃ₗᵢ[ℝ] (𝒲.sum X X).obj => f (𝒲.inl X X x)) h
    exact (braiding_inl 𝒰 𝒲 X X x).symm.trans this
  have h2 := (𝒲.chosenSum X X).isOrthSum.inner_eq_zero x x
  rw [h1] at h2
  exact hx ((𝒲.inl X X).injective ((inner_self_eq_zero.1 h2).trans (map_zero _).symm))

/-- `(f, 0) ⊕ (g, 0) = (f ⊕ g, 0)` in `J_G^𝒲`: `I_G^𝒲 → J_G^𝒲` preserves `⊕` on arrows (fails if
`⊕` on `J_G^𝒲` does not extend `⊕` on `I_G^𝒲`, e.g. swapped summands or a nonzero vector).
Catalogue: ht-def-the-category-j-g-of-thom-g-spaces. -/
theorem toGThomCat_map_tensorHom (𝒰 : GUniverse G U) (𝒲 : 𝒰.CofinalSubcollection.{0, 0, 0})
    {V V' W W' : GThomCat 𝒲.carrier} (e : V.obj ≃ₗᵢ[ℝ] V'.obj) (e' : W.obj ≃ₗᵢ[ℝ] W'.obj) :
    GThomCat.tensorHom (GThomCat.ofEquiv e) (GThomCat.ofEquiv e') =
      GThomCat.ofEquiv (V := GThomCat.sum 𝒲 V W) (W := GThomCat.sum 𝒲 V' W')
        (GIsoCat.tensorEquiv (A := V.toGIsoCat) (A' := V'.toGIsoCat) (B := W.toGIsoCat)
          (B' := W'.toGIsoCat) e e') := by
  refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext ?_) ?_))
  · intro x
    induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
    case add x y hx hy => simp only [map_add, hx, hy]
    all_goals simp only [Function.comp_apply, LinearIsometry.coe_comp,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.IsOrthSum.equiv_inl,
      LinearIsometry.IsOrthSum.equiv_inr, LinearIsometry.IsOrthSum.isometry_inl,
      LinearIsometry.IsOrthSum.isometry_inr, map_zero, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe, add_zero, GIsoCat.tensorEquiv,
      GThomCat.tensorBundle, GThomCat.tensorIsometry, GThomCat.isometry]
  · (try simp only [add_zero, map_zero, GThomCat.tensorBundle, GThomCat.tensorIsometry,
     GThomCat.isometry]); try abel

/-- `(f, x) ⊕ (f', x') = (f ⊕ f', i x + j x')` in `J_G^𝒲` (fails if the vectors are dropped; an
`rfl` unfolding of `tensorHom`).
Catalogue: ht-def-the-category-j-g-of-thom-g-spaces. -/
theorem thom_tensorHom_vec (𝒰 : GUniverse G U) (𝒲 : 𝒰.CofinalSubcollection.{0, 0, 0})
    {V V' W W' : GThomCat 𝒲.carrier} (p : OrthogonalComplementBundle V.obj V'.obj)
    (q : OrthogonalComplementBundle W.obj W'.obj) :
    ∃ r : OrthogonalComplementBundle (GThomCat.sum 𝒲 V W).obj (GThomCat.sum 𝒲 V' W').obj,
      GThomCat.tensorHom (OnePoint.some p : V ⟶ V') (OnePoint.some q : W ⟶ W') =
        OnePoint.some r ∧
      r.1.2 = 𝒲.inl V'.toGIsoCat W'.toGIsoCat p.1.2 + 𝒲.inr V'.toGIsoCat W'.toGIsoCat q.1.2 :=
  ⟨_, rfl, rfl⟩

/-- `∞` is absorbing for `⊕` on `J_G^𝒲` (an `rfl` unfolding of `tensorHom`).
Catalogue: ht-def-the-category-j-g-of-thom-g-spaces. -/
theorem thom_tensorHom_infty (𝒰 : GUniverse G U) (𝒲 : 𝒰.CofinalSubcollection.{0, 0, 0})
    {V V' W W' : GThomCat 𝒲.carrier} (q : W ⟶ W') :
    letI := GThomCat.monoidalCategory 𝒲
    MonoidalCategoryStruct.tensorHom (OnePoint.infty : V ⟶ V') q = OnePoint.infty :=
  rfl

/-- `w ↦ w • i`, the isometric inclusion `ℝ → ℂ` of the imaginary axis `iℝ`.
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
def imLI : ℝ →ₗᵢ[ℝ] ℂ where
  toLinearMap := LinearMap.toSpanSingleton ℝ ℂ Complex.I
  norm_map' w := by simp

/-- `ℂ = ℝ ⊕ iℝ`: the real axis `ofRealLI` and the imaginary axis `imLI` are orthogonal isometric
copies of `ℝ` spanning `ℂ` (fails for `imLI` replaced by `ofRealLI`: not orthogonal). Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
theorem ofReal_isOrthSum_im : Complex.ofRealLI.IsOrthSum imLI :=
  LinearIsometry.IsOrthSum.of_forall_mem
    (fun v w => by simp [imLI, Complex.inner])
    fun z => by
      refine Submodule.mem_sup.2
        ⟨(z.re : ℂ), ⟨z.re, rfl⟩, z.im • Complex.I, ⟨z.im, rfl⟩, ?_⟩
      apply Complex.ext <;> simp

/-- The sign action of `ℤˣ` on `ℝ`: `-1` acts by `x ↦ -x`. -/
def sgnAct : ℤˣ →* (ℝ ≃ₗᵢ[ℝ] ℝ) where
  toFun g := if (g : ℤ) = 1 then 1 else LinearIsometryEquiv.neg ℝ
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      refine LinearIsometryEquiv.ext fun x => ?_ <;>
      simp [LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_neg]

/-- The action of `ℤˣ` on `ℂ` by complex conjugation: `-1` acts by `z ↦ z̄`. -/
def conjAct : ℤˣ →* (ℂ ≃ₗᵢ[ℝ] ℂ) where
  toFun g := if (g : ℤ) = 1 then 1 else Complex.conjLIE
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      refine LinearIsometryEquiv.ext fun x => ?_ <;>
      simp [LinearIsometryEquiv.coe_mul, Complex.conjLIE_apply]

/-- The sign line `ℝ^σ` of `ℤˣ`. -/
abbrev signZ : GInnerProductSpace.{0, 0} ℤˣ :=
  { carrier := ℝ, act := sgnAct, continuous_act := fun _ => continuous_of_discreteTopology }

/-- `ℂ` with `ℤˣ` acting by complex conjugation, `ℝ ⊕ iℝ^σ`. -/
abbrev conjZ : GInnerProductSpace.{0, 0} ℤˣ :=
  { carrier := ℂ, act := conjAct, continuous_act := fun _ => continuous_of_discreteTopology }

/-- All `ℤˣ`-inner product spaces. -/
abbrev 𝒱Z : Set (GInnerProductSpace.{0, 0} ℤˣ) := Set.univ
/-- The trivial line `ℝ` in `I_{ℤˣ}`. -/
abbrev iTZ : GIsoCat 𝒱Z := ⟨triv ℤˣ ℝ, trivial⟩
/-- The sign line `ℝ^σ` in `I_{ℤˣ}`. -/
abbrev iSZ : GIsoCat 𝒱Z := ⟨signZ, trivial⟩

/-- `-1 ∈ ℤˣ` moves every arrow `f : ℝ → ℝ^σ` of `I_{ℤˣ}`, and there is one: `-1` fixes `ℝ` and
negates `ℝ^σ`, so its conjugate is `(-1) · f = -f` (fails for a trivial action on arrows, or one
that ignores the action on the target; `ℤˣ` is not a group of isometries, so no group law on the
hom-set competes with `•`).
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
theorem neg_smul_signIso_ne : Nonempty (iTZ ⟶ iSZ) ∧ ∀ f : iTZ ⟶ iSZ, (-1 : ℤˣ) • f ≠ f := by
  refine ⟨⟨LinearIsometryEquiv.refl ℝ ℝ⟩, fun f h => ?_⟩
  let e : ℝ ≃ₗᵢ[ℝ] ℝ := f
  have h1 : sgnAct (-1) (e 1) = e 1 := congrArg (fun k : ℝ ≃ₗᵢ[ℝ] ℝ => k 1) h
  have h2 : sgnAct (-1) (e 1) = -(e 1) := by simp [sgnAct, LinearIsometryEquiv.coe_neg]
  have h3 : e 1 = 0 := by linarith
  exact one_ne_zero (e.injective (h3.trans (map_zero e).symm))

/-- `(-1) · 𝟙 = 𝟙` on a trivial line: conjugation, not the group law, for `O(1)` acting on
`I_G(ℝ, ℝ)` (where `O(1) = ℝ ≃ₗᵢ[ℝ] ℝ` is the hom-set itself and `(-1) * 𝟙 = -𝟙`), and for `ℤˣ`
on the trivial line of `I_{ℤˣ}`.
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
theorem neg_smul_id_trivial :
    (LinearIsometryEquiv.neg ℝ : O1) • 𝟙 iT = 𝟙 iT ∧ (-1 : ℤˣ) • 𝟙 iTZ = 𝟙 iTZ :=
  ⟨(smul_eq_self_iff (LinearIsometryEquiv.refl ℝ iT.obj)).2 (fun _ _ => rfl) _,
    (smul_eq_self_iff (LinearIsometryEquiv.refl ℝ iTZ.obj)).2 (fun _ _ => rfl) _⟩

/-- The orthogonal `ℤˣ`-sum `ℂ = ℝ ⊕ iℝ^σ`: the real axis (trivial) and the imaginary axis (sign)
are `ℤˣ`-equivariant orthogonal isometric copies spanning `ℂ` with complex conjugation
(Mandell–May, Definition II.2.1); `-1` acts non-trivially on the second summand. Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
def conjOrthSum : OrthSum 𝒱Z (triv ℤˣ ℝ) signZ where
  obj := conjZ
  mem := trivial
  inl := Complex.ofRealLI
  inr := imLI
  inl_isEquivariant g x := by
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp [conjAct, Complex.conjLIE_apply]
  inr_isEquivariant g x := by
    rcases Int.units_eq_one_or g with rfl | rfl <;>
      simp [conjAct, sgnAct, imLI, Complex.conjLIE_apply, LinearIsometryEquiv.coe_neg]
  isOrthSum := ofReal_isOrthSum_im

/-- The zero member `0 ⊆ ℝ` of `𝒱Z`: the empty sum of Mandell–May, Definition II.2.1 (the
structure forces dimension `0`; this is the standard unit, not a degenerate choice). Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
def zeroMemberZ : ZeroMember 𝒱Z where
  obj := triv ℤˣ (⊥ : Submodule ℝ ℝ)
  mem := trivial
  finrank_eq_zero := finrank_bot (R := ℝ) (M := ℝ)

/-! ### The representation on an indexing space -/

/-- The action of `G` on `𝒰.subRep S hS` is the action of the universe, restricted to `S`. -/
theorem subRep_act_coe (𝒰 : GUniverse G U) (S : Submodule ℝ U) (hS : S ∈ 𝒰.indexingSet.carrier)
    (g : G) (v : S) : S.subtype ((𝒰.subRep S hS).act g v) = 𝒰.act g v :=
  rfl

/-- A vector of `S` that `g` moves in the universe is moved by `g` in `𝒰.subRep S hS`: the
representation on an indexing space is as faithful as the universe allows. -/
theorem subRep_act_ne (𝒰 : GUniverse G U) (S : Submodule ℝ U) (hS : S ∈ 𝒰.indexingSet.carrier)
    {g : G} (v : S) (h : 𝒰.act g (v : U) ≠ v) : (𝒰.subRep S hS).act g v ≠ v :=
  fun h' => h (congrArg Subtype.val h')

/-- `𝒰.subRep S hS` has the dimension of `S`. -/
theorem finrank_subRep (𝒰 : GUniverse G U) (S : Submodule ℝ U) (hS : S ∈ 𝒰.indexingSet.carrier) :
    finrank ℝ (𝒰.subRep S hS) = finrank ℝ S :=
  rfl

section SignLine

open HT.Witnesses.AlgebraicTopology.Spectrum.LMS.ChangeOfGroup ChangeOfGroupSanity

/-- The vector `(0, e₀)` of `ℝ^∞ ⊕ (ℝ^∞)^σ`. -/
abbrev signVec : WithLp 2 (↥realInfty × ↥realInfty) := WithLp.toLp 2 (0, basisZero)

/-- The vector `(e₀, e₀)` of `ℝ^∞ ⊕ (ℝ^∞)^σ`. -/
abbrev diagVec : WithLp 2 (↥realInfty × ↥realInfty) := WithLp.toLp 2 (basisZero, basisZero)

/-- `-1` negates the vectors of the line through `(0, e₀)`. -/
theorem signRealUniverse_act_neg_one {x : WithLp 2 (↥realInfty × ↥realInfty)}
    (hx : x ∈ ℝ ∙ signVec) : signRealUniverse.act (-1) x = -x := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [map_smul, ← smul_neg]
  congr 1
  refine dbl_ext ?_ ?_
  · change (signAct (-1 : ℤˣ) signVec).fst = _
    rw [signAct_fst]
    exact neg_zero.symm
  · change (signAct (-1 : ℤˣ) signVec).snd = _
    rw [signAct_snd]
    have : ((((-1 : ℤˣ) : ℤ) : ℝ)) = -1 := by norm_num
    rw [this, neg_one_smul]
    rfl

/-- The line through `(0, e₀)` is an indexing space of `ℝ^∞ ⊕ (ℝ^∞)^σ`. -/
theorem signLine_mem : (ℝ ∙ signVec) ∈ signRealUniverse.indexingSet.carrier := by
  refine ⟨inferInstance, fun g x hx => ?_⟩
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [map_one]; exact hx
  · rw [signRealUniverse_act_neg_one hx]; exact neg_mem hx

/-- On the line through `(0, e₀)` the representation `subRep` is the sign line: `-1` acts by
`v ↦ -v`, on a space of dimension one. -/
theorem subRep_signLine :
    finrank ℝ (signRealUniverse.subRep _ signLine_mem) = 1 ∧
      ∀ v : signRealUniverse.subRep _ signLine_mem,
        (signRealUniverse.subRep _ signLine_mem).act (-1) v = -v := by
  refine ⟨finrank_span_singleton fun h => basisZero_ne_zero (congrArg WithLp.snd h), fun v => ?_⟩
  exact Subtype.ext (signRealUniverse_act_neg_one v.2)

/-- The line through `(e₀, e₀)` is not an indexing space of `ℝ^∞ ⊕ (ℝ^∞)^σ`, as `-1` carries it
off itself: it has no representation `subRep`. -/
theorem diagLine_not_mem : (ℝ ∙ diagVec) ∉ signRealUniverse.indexingSet.carrier := by
  rintro ⟨-, h⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
    (h (-1) diagVec (Submodule.mem_span_singleton_self _))
  have h1 := congrArg WithLp.fst ha
  have h2 := congrArg WithLp.snd ha
  change a • basisZero = (signAct (-1 : ℤˣ) diagVec).fst at h1
  change a • basisZero = (signAct (-1 : ℤˣ) diagVec).snd at h2
  rw [signAct_fst] at h1
  rw [signAct_snd] at h2
  have h3 : ((((-1 : ℤˣ) : ℤ) : ℝ)) = -1 := by norm_num
  rw [h3, neg_one_smul] at h2
  change a • basisZero = basisZero at h1
  change a • basisZero = -basisZero at h2
  have h4 : (2 : ℝ) • basisZero = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h1]; rw [h2]; exact neg_add_cancel _
  exact basisZero_ne_zero ((smul_eq_zero.1 h4).resolve_left two_ne_zero)

end SignLine

/-! ### Conjugation -/

/-! ### Orthogonal sums of isometries -/

section IsOrthSum

variable {X V W : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {i : V →ₗᵢ[ℝ] X} {j : W →ₗᵢ[ℝ] X}

/-- In an orthogonal sum the second summand is the orthogonal complement of the first. -/
theorem range_eq_orthogonal_of_isOrthSum (h : i.IsOrthSum j) :
    LinearMap.range j.toLinearMap = (LinearMap.range i.toLinearMap)ᗮ := by
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨w, rfl⟩
    refine (Submodule.mem_orthogonal _ _).2 ?_
    rintro _ ⟨v, rfl⟩
    exact h.inner_eq_zero v w
  · obtain ⟨v, w, rfl⟩ := h.exists_eq_add x
    have h0 : inner ℝ (i v) (i v + j w) = 0 :=
      (Submodule.mem_orthogonal _ _).1 hx (i v) ⟨v, rfl⟩
    rw [inner_add_right, h.inner_eq_zero, add_zero, inner_self_eq_zero] at h0
    rw [h0, zero_add]
    exact ⟨w, rfl⟩

/-- Two isometries from spaces of finite dimension form an orthogonal sum exactly when the image
of the second is the orthogonal complement of the image of the first. -/
theorem isOrthSum_iff_range_eq_orthogonal [FiniteDimensional ℝ V] :
    i.IsOrthSum j ↔ LinearMap.range j.toLinearMap = (LinearMap.range i.toLinearMap)ᗮ := by
  refine ⟨range_eq_orthogonal_of_isOrthSum, fun h => ?_⟩
  refine LinearIsometry.IsOrthSum.of_forall_mem (fun v w => ?_) fun x => ?_
  · have hw : j w ∈ (LinearMap.range i.toLinearMap)ᗮ := h ▸ ⟨w, rfl⟩
    exact (Submodule.mem_orthogonal _ _).1 hw (i v) ⟨v, rfl⟩
  · rw [h, Submodule.sup_orthogonal_of_hasOrthogonalProjection]
    exact Submodule.mem_top

/-- The dimension of an orthogonal sum is the sum of the dimensions of its summands. -/
theorem finrank_eq_add_of_isOrthSum [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (h : i.IsOrthSum j) : finrank ℝ X = finrank ℝ V + finrank ℝ W := by
  have hinf : LinearMap.range i.toLinearMap ⊓ LinearMap.range j.toLinearMap = ⊥ := by
    rw [range_eq_orthogonal_of_isOrthSum h]
    exact Submodule.inf_orthogonal_eq_bot _
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range i.toLinearMap)
    (LinearMap.range j.toLinearMap)
  rw [h.range_sup, hinf, finrank_bot, finrank_top, LinearMap.finrank_range_of_inj
    (f := i.toLinearMap) i.injective, LinearMap.finrank_range_of_inj (f := j.toLinearMap)
    j.injective] at h1
  exact h1

end IsOrthSum

/-- The real axis and the zero subspace of `ℂ` are orthogonal, but they do not span `ℂ`: they
do not form an orthogonal sum. -/
theorem not_isOrthSum_ofReal_bot :
    ¬ Complex.ofRealLI.IsOrthSum (⊥ : Submodule ℝ ℂ).subtypeₗᵢ := fun h => by
  have h1 := finrank_eq_add_of_isOrthSum h
  rw [Complex.finrank_real_complex, Module.finrank_self, finrank_bot] at h1
  omega

/-- The whole of `ℂ` and its real axis span `ℂ`, but they are not orthogonal: they do not form an
orthogonal sum. -/
theorem not_isOrthSum_id_ofReal :
    ¬ (LinearIsometry.id : ℂ →ₗᵢ[ℝ] ℂ).IsOrthSum Complex.ofRealLI := fun h => by
  have h1 := h.inner_eq_zero 1 1
  simp at h1

/-! ### Zero members and orthogonal sums in a collection -/

section Members

variable {𝒱 : Set (GInnerProductSpace.{0, 0} G)}

/-- A zero member has the zero vector alone. -/
theorem zeroMember_eq_zero (Z : ZeroMember 𝒱) (x : Z.obj) : x = 0 :=
  haveI := Module.finrank_zero_iff.1 Z.finrank_eq_zero
  Subsingleton.elim x 0

/-- Two zero members are isometric by exactly one isometry, and it is equivariant: the choice of
a zero member is a choice up to unique isomorphism. -/
theorem zeroMember_unique (Z Z' : ZeroMember 𝒱) :
    ∃ e : Z.obj ≃ₗᵢ[ℝ] Z'.obj, IsEquivariant Z.obj Z'.obj e ∧
      ∀ e' : Z.obj ≃ₗᵢ[ℝ] Z'.obj, e' = e := by
  have hZ : Subsingleton Z.obj := Module.finrank_zero_iff.1 Z.finrank_eq_zero
  have hZ' : Subsingleton Z'.obj := Module.finrank_zero_iff.1 Z'.finrank_eq_zero
  let e : Z.obj ≃ₗᵢ[ℝ] Z'.obj :=
    { toFun := 0
      invFun := 0
      map_add' := fun _ _ => Subsingleton.elim _ _
      map_smul' := fun _ _ => Subsingleton.elim _ _
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      norm_map' := fun x => by rw [Subsingleton.elim x 0, norm_zero]; exact norm_zero }
  exact ⟨e, fun _ _ => Subsingleton.elim _ _,
    fun e' => LinearIsometryEquiv.ext fun _ => Subsingleton.elim _ _⟩

variable {V W : GInnerProductSpace.{0, 0} G}

/-- The group acts on an orthogonal sum summand by summand. -/
theorem orthSum_act_add (S : OrthSum 𝒱 V W) (g : G) (v : V) (w : W) :
    S.obj.act g (S.inl v + S.inr w) = S.inl (V.act g v) + S.inr (W.act g w) := by
  rw [map_add, S.inl_isEquivariant g v, S.inr_isEquivariant g w]

/-- The dimension of an orthogonal sum of `V` and `W` is the sum of their dimensions. -/
theorem finrank_orthSum (S : OrthSum 𝒱 V W) :
    finrank ℝ S.obj = finrank ℝ V + finrank ℝ W :=
  finrank_eq_add_of_isOrthSum S.isOrthSum

/-- If the group acts trivially on an orthogonal sum of `V` and `W`, it acts trivially on `V` and
on `W`. -/
theorem act_eq_of_orthSum_act_eq (S : OrthSum 𝒱 V W) (h : ∀ g (x : S.obj), S.obj.act g x = x)
    (g : G) : (∀ v : V, V.act g v = v) ∧ ∀ w : W, W.act g w = w :=
  ⟨fun v => S.inl.injective ((S.inl_isEquivariant g v).trans (h g _)),
    fun w => S.inr.injective ((S.inr_isEquivariant g w).trans (h g _))⟩

/-- Two orthogonal sums of `V` and `W` are isometric by exactly one isometry that respects the
inclusions of `V` and `W`, and it is equivariant: the choice of an orthogonal sum is a choice up
to unique isomorphism of `G`-inner product spaces. -/
theorem orthSum_unique (S S' : OrthSum 𝒱 V W) :
    ∃ e : S.obj ≃ₗᵢ[ℝ] S'.obj, IsEquivariant S.obj S'.obj e ∧
      (∀ v, e (S.inl v) = S'.inl v) ∧ (∀ w, e (S.inr w) = S'.inr w) ∧
      ∀ e' : S.obj ≃ₗᵢ[ℝ] S'.obj, (∀ v, e' (S.inl v) = S'.inl v) →
        (∀ w, e' (S.inr w) = S'.inr w) → e' = e := by
  refine ⟨S.isOrthSum.equiv S'.isOrthSum, fun g x => ?_, S.isOrthSum.equiv_inl S'.isOrthSum,
    S.isOrthSum.equiv_inr S'.isOrthSum, fun e' h1 h2 => LinearIsometryEquiv.ext fun x => ?_⟩
  · induction x using S.isOrthSum.induction with
    | inl v =>
      rw [← S.inl_isEquivariant g v, S.isOrthSum.equiv_inl, S.isOrthSum.equiv_inl,
        S'.inl_isEquivariant g v]
    | inr w =>
      rw [← S.inr_isEquivariant g w, S.isOrthSum.equiv_inr, S.isOrthSum.equiv_inr,
        S'.inr_isEquivariant g w]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  · induction x using S.isOrthSum.induction with
    | inl v => rw [h1, S.isOrthSum.equiv_inl]
    | inr w => rw [h2, S.isOrthSum.equiv_inr]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

end Members

end UniverseSanity

namespace UniverseSanity

universe w v

/-- The arrows of `I_G^𝒱` are all linear isometric isomorphisms, equivariant or not: from the
trivial line to the sign line of `O(1)` the identity of `ℝ` is an arrow, it is not equivariant and
`-1` moves it to its negative. Hence `I_G^𝒱` is larger than the category `GI^𝒱` of its fixed
arrows, in which these two objects have no arrow between them. -/
theorem hom_triv_signRep_not_isEquivariant :
    Nonempty (GIsoCat.Hom (⟨triv O1 ℝ, trivial⟩ : GIsoCat (Set.univ : Set (GInnerProductSpace O1)))
        ⟨signRep, trivial⟩) ∧
      ¬ IsEquivariant (triv O1 ℝ) signRep (LinearIsometryEquiv.refl ℝ ℝ) ∧
      GIsoCat.conj (V := triv O1 ℝ) (W := signRep) (LinearIsometryEquiv.neg ℝ)
          (LinearIsometryEquiv.refl ℝ ℝ) = LinearIsometryEquiv.neg ℝ := by
  refine ⟨⟨LinearIsometryEquiv.refl ℝ ℝ⟩, fun h => ?_, LinearIsometryEquiv.ext fun x => rfl⟩
  have h1 : (1 : ℝ) = -1 := h (LinearIsometryEquiv.neg ℝ) (1 : ℝ)
  norm_num at h1

end UniverseSanity

/-! ### The sphere functor carries sums to smash products -/

namespace UniverseSanity

section SphereSmash

variable {G : Type} [Group G] [TopologicalSpace G]

/-- An orthogonal sum is homeomorphic to the product of its two summands. -/
def orthSumHomeomorph {𝒱 : Set (GInnerProductSpace.{0, 0} G)}
    {V W : GInnerProductSpace.{0, 0} G} (S : OrthSum 𝒱 V W) : V × W ≃ₜ S.obj where
  toFun p := S.inl p.1 + S.inr p.2
  invFun x := (S.inl.toContinuousLinearMap.adjoint x, S.inr.toContinuousLinearMap.adjoint x)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · simp only [map_add, LinearIsometry.adjoint_apply_self,
        S.isOrthSum.symm.adjoint_inr_apply_inl, add_zero]
    · simp only [map_add, LinearIsometry.adjoint_apply_self,
        S.isOrthSum.adjoint_inr_apply_inl, zero_add]
  right_inv x := by
    obtain ⟨v, w, rfl⟩ := S.isOrthSum.exists_eq_add x
    simp only [map_add, LinearIsometry.adjoint_apply_self,
      S.isOrthSum.adjoint_inr_apply_inl, S.isOrthSum.symm.adjoint_inr_apply_inl,
      zero_add, add_zero]
  continuous_toFun :=
    (S.inl.continuous.comp continuous_fst).add (S.inr.continuous.comp continuous_snd)
  continuous_invFun :=
    (ContinuousLinearMap.continuous _).prodMk (ContinuousLinearMap.continuous _)

/-- `S^V ∧ S^W ≅ S^(V ⊕ W)` as based `G`-spaces: there is a homeomorphism from the smash product
of the two values of the sphere functor onto the value at the sum which keeps the basepoint,
adds finite points and commutes with the three actions (fails for spheres based at the origin,
for the trivial action on one sphere only, or for a sum that does not span).
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
theorem sphere_smash_orthSum {𝒱 : Set (GInnerProductSpace.{0, 0} G)} {V W : GIsoCat 𝒱}
    (S : OrthSum 𝒱 V.obj W.obj) :
    ∃ Λ : SmashProduct (ContAction.Based.pt ((GIsoCat.sphereFunctor 𝒱).obj V).obj)
          (ContAction.Based.pt ((GIsoCat.sphereFunctor 𝒱).obj W).obj) ≃ₜ
        ((GIsoCat.sphereFunctor 𝒱).obj ⟨S.obj, S.mem⟩).obj.right.obj.V,
      Λ (SmashProduct.base _ _) =
          ContAction.Based.pt ((GIsoCat.sphereFunctor 𝒱).obj ⟨S.obj, S.mem⟩).obj ∧
        (∀ (v : V.obj) (w : W.obj),
          Λ (SmashProduct.mk _ _ (v : OnePoint V.obj) (w : OnePoint W.obj)) =
            ((S.inl v + S.inr w : S.obj) : OnePoint S.obj)) ∧
        ∀ g x y, Λ (SmashProduct.mk _ _
            (ContAction.Based.act ((GIsoCat.sphereFunctor 𝒱).obj V).obj g x)
            (ContAction.Based.act ((GIsoCat.sphereFunctor 𝒱).obj W).obj g y)) =
          ContAction.Based.act ((GIsoCat.sphereFunctor 𝒱).obj ⟨S.obj, S.mem⟩).obj g
            (Λ (SmashProduct.mk _ _ x y)) :=
  ⟨OnePoint.smashHomeomorph (orthSumHomeomorph S), rfl, fun _ _ => rfl, fun g x y =>
    OnePoint.smashHomeomorph_equivariant (orthSumHomeomorph S) (V.obj.act g).toHomeomorph
      (W.obj.act g).toHomeomorph (S.obj.act g).toHomeomorph
      (fun v w => show S.inl (V.obj.act g v) + S.inr (W.obj.act g w) =
          S.obj.act g (S.inl v + S.inr w) by
        rw [map_add, S.inl_isEquivariant g v, S.inr_isEquivariant g w]) x y⟩

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}
  {𝒲 : 𝒰.CofinalSubcollection.{0, 0, 0}}

/-- The product `S^V × S^W → S^(V ⊕ W)` of the chosen sum, whose quotient is the homeomorphism of
`sphere_smash_orthSum`. -/
def sphereProd (V W : GIsoCat 𝒲.carrier) (x : OnePoint V.obj) (y : OnePoint W.obj) :
    OnePoint (𝒲.sum V W).obj :=
  OnePoint.prodExt (orthSumHomeomorph (𝒲.chosenSum V W)) (x, y)

/-- The map an arrow of `I_G` induces on spheres, as a map of one-point compactifications. -/
abbrev sphereArrow {V W : GIsoCat 𝒲.carrier} (f : V ⟶ W) : OnePoint V.obj → OnePoint W.obj :=
  ContAction.Based.Arrows.Hom.toContinuousMap ((GIsoCat.sphereFunctor 𝒲.carrier).map f)

/-- `S^f ∧ S^f' = S^(f ⊕ f')` under `S^V ∧ S^W ≅ S^(V ⊕ W)`: the comparison is natural in both
variables (fails for a sphere functor that forgets or inverts its arrows).
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
theorem sphereProd_natural {V V' W W' : GIsoCat 𝒲.carrier} (f : V ⟶ V') (f' : W ⟶ W')
    (x : OnePoint V.obj) (y : OnePoint W.obj) :
    letI := GIsoCat.monoidalCategory 𝒲
    sphereArrow (MonoidalCategoryStruct.tensorHom f f') (sphereProd V W x y) =
      sphereProd V' W' (sphereArrow f x) (sphereArrow f' y) := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe v =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      refine congrArg OnePoint.some (show GIsoCat.tensorEquiv f f'
          (𝒲.inl V W v + 𝒲.inr V W w) = _ from ?_)
      simp only [map_add, GIsoCat.tensorEquiv, LinearIsometry.IsOrthSum.equiv_inl,
        LinearIsometry.IsOrthSum.equiv_inr, LinearIsometry.coe_comp, Function.comp_apply]
      rfl

/-- The comparison respects the symmetry: `S^β` turns `x ∧ y` into `y ∧ x`.
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
theorem sphereProd_symm (V W : GIsoCat 𝒲.carrier) (x : OnePoint V.obj) (y : OnePoint W.obj) :
    letI := GIsoCat.monoidalCategory 𝒲
    letI := GIsoCat.symmetricCategory 𝒲
    sphereArrow (β_ V W).hom (sphereProd V W x y) = sphereProd W V y x := by
  induction x using OnePoint.rec with
  | infty => induction y using OnePoint.rec <;> rfl
  | coe v =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      refine congrArg OnePoint.some (show GIsoCat.braidingEquiv V W
          (𝒲.inl V W v + 𝒲.inr V W w) = 𝒲.inl W V w + 𝒲.inr W V v from ?_)
      simp only [map_add, GIsoCat.braidingEquiv, LinearIsometry.IsOrthSum.equiv_inl,
        LinearIsometry.IsOrthSum.equiv_inr]
      exact add_comm _ _

/-- The comparison respects the associator: `S^α` turns `(x ∧ y) ∧ z` into `x ∧ (y ∧ z)`.
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
theorem sphereProd_assoc (A B C : GIsoCat 𝒲.carrier) (x : OnePoint A.obj) (y : OnePoint B.obj)
    (z : OnePoint C.obj) :
    letI := GIsoCat.monoidalCategory 𝒲
    sphereArrow (MonoidalCategoryStruct.associator A B C).hom
        (sphereProd (𝒲.sum A B) C (sphereProd A B x y) z) =
      sphereProd A (𝒲.sum B C) x (sphereProd B C y z) := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe a =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe b =>
      induction z using OnePoint.rec with
      | infty => rfl
      | coe c =>
        refine congrArg OnePoint.some (show GIsoCat.assocEquiv A B C
            (𝒲.inl (𝒲.sum A B) C (𝒲.inl A B a + 𝒲.inr A B b) + 𝒲.inr (𝒲.sum A B) C c) =
          𝒲.inl A (𝒲.sum B C) a +
            𝒲.inr A (𝒲.sum B C) (𝒲.inl B C b + 𝒲.inr B C c) from ?_)
        simp only [map_add, GIsoCat.assocEquiv, LinearIsometry.IsOrthSum.equiv_inl,
          LinearIsometry.IsOrthSum.equiv_inr, LinearIsometry.IsOrthSum.isometry_inl,
          LinearIsometry.IsOrthSum.isometry_inr, LinearIsometry.coe_comp, Function.comp_apply]
        exact add_assoc _ _ _

/-- The comparison respects the units: the origin of `S^0` is a unit for `∧` up to `S^λ` and
`S^ρ`, so `S^0` is the smash unit (with `sphere_zero_two_points`).
Catalogue: ht-def-the-category-i-g-v-of-linear-isometries. -/
theorem sphereProd_unit (A : GIsoCat 𝒲.carrier) (x : OnePoint A.obj) :
    letI := GIsoCat.monoidalCategory 𝒲
    sphereArrow (MonoidalCategoryStruct.leftUnitor A).hom
        (sphereProd 𝒲.zero A ((0 : 𝒲.zero.obj) : OnePoint 𝒲.zero.obj) x) = x ∧
      sphereArrow (MonoidalCategoryStruct.rightUnitor A).hom
        (sphereProd A 𝒲.zero x ((0 : 𝒲.zero.obj) : OnePoint 𝒲.zero.obj)) = x := by
  induction x using OnePoint.rec with
  | infty => exact ⟨rfl, rfl⟩
  | coe a =>
    refine ⟨congrArg OnePoint.some (show GIsoCat.leftUnitorEquiv A
        (𝒲.inl 𝒲.zero A 0 + 𝒲.inr 𝒲.zero A a) = a from ?_),
      congrArg OnePoint.some (show GIsoCat.rightUnitorEquiv A
        (𝒲.inl A 𝒲.zero a + 𝒲.inr A 𝒲.zero 0) = a from ?_)⟩
    · simp only [map_zero, zero_add, GIsoCat.leftUnitorEquiv,
        LinearIsometry.IsOrthSum.equiv_inr, LinearIsometry.id_apply]
    · simp only [map_zero, add_zero, GIsoCat.rightUnitorEquiv,
        LinearIsometry.IsOrthSum.equiv_inl, LinearIsometry.id_apply]

/-- `⊕` of arrows commutes with conjugation: `g · (f ⊕ f') = (g · f) ⊕ (g · f')`. -/
theorem conj_tensorEquiv {A A' B B' : GIsoCat 𝒲.carrier} (g : G) (f : A.obj ≃ₗᵢ[ℝ] A'.obj)
    (f' : B.obj ≃ₗᵢ[ℝ] B'.obj) :
    GIsoCat.conj g (GIsoCat.tensorEquiv (A := A) (A' := A') (B := B) (B' := B') f f') =
      GIsoCat.tensorEquiv (A := A) (A' := A') (B := B) (B' := B')
        (GIsoCat.conj g f) (GIsoCat.conj g f') := by
  refine LinearIsometryEquiv.ext fun x => ?_
  induction x using ((𝒲.chosenSum A B).isOrthSum).induction with
  | inl v =>
    change (𝒲.sum A' B').obj.act g
      (GIsoCat.tensorEquiv f f' ((𝒲.sum A B).obj.act g⁻¹ (𝒲.inl A B v))) = _
    rw [← (𝒲.chosenSum A B).inl_isEquivariant g⁻¹ v]
    simp only [GIsoCat.tensorEquiv, GIsoCat.conj, LinearIsometry.IsOrthSum.equiv_inl,
      LinearIsometry.coe_comp, Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.coe_trans]
    exact ((𝒲.chosenSum A' B').inl_isEquivariant g _).symm
  | inr w =>
    change (𝒲.sum A' B').obj.act g
      (GIsoCat.tensorEquiv f f' ((𝒲.sum A B).obj.act g⁻¹ (𝒲.inr A B w))) = _
    rw [← (𝒲.chosenSum A B).inr_isEquivariant g⁻¹ w]
    simp only [GIsoCat.tensorEquiv, GIsoCat.conj, LinearIsometry.IsOrthSum.equiv_inr,
      LinearIsometry.coe_comp, Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.coe_trans]
    exact ((𝒲.chosenSum A' B').inr_isEquivariant g _).symm
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `⊕` of arrows is continuous for the topologies of the spaces of arrows. -/
theorem continuous_tensorHom (A A' B B' : GIsoCat 𝒲.carrier) :
    letI := GIsoCat.monoidalCategory 𝒲
    Continuous fun p : (A ⟶ A') × (B ⟶ B') => MonoidalCategoryStruct.tensorHom p.1 p.2 := by
  have h1 : Continuous fun f : A ⟶ A' =>
      (f : A.obj ≃ₗᵢ[ℝ] A'.obj).toLinearIsometry.toContinuousLinearMap := continuous_induced_dom
  have h2 : Continuous fun f : B ⟶ B' =>
      (f : B.obj ≃ₗᵢ[ℝ] B'.obj).toLinearIsometry.toContinuousLinearMap := continuous_induced_dom
  refine continuous_induced_rng.2 ?_
  have k1 := ((continuous_const (y := (𝒲.inl A' B').toContinuousLinearMap)).clm_comp
    (h1.comp (continuous_fst (X := A ⟶ A') (Y := B ⟶ B')))).clm_comp
      (continuous_const (y := (𝒲.inl A B).toContinuousLinearMap.adjoint))
  have k2 := ((continuous_const (y := (𝒲.inr A' B').toContinuousLinearMap)).clm_comp
    (h2.comp (continuous_snd (X := A ⟶ A') (Y := B ⟶ B')))).clm_comp
      (continuous_const (y := (𝒲.inr A B).toContinuousLinearMap.adjoint))
  exact (k1.add k2).congr fun p => ContinuousLinearMap.ext fun x => rfl

/-- The symmetry, the associator and the unitors are equivariant, so fixed by conjugation. -/
theorem isEquivariant_structureMaps (A B C : GIsoCat 𝒲.carrier) :
    IsEquivariant (𝒲.sum A B).obj (𝒲.sum B A).obj (GIsoCat.braidingEquiv A B) ∧
      IsEquivariant (𝒲.sum (𝒲.sum A B) C).obj (𝒲.sum A (𝒲.sum B C)).obj
        (GIsoCat.assocEquiv A B C) ∧
      IsEquivariant (𝒲.sum 𝒲.zero A).obj A.obj (GIsoCat.leftUnitorEquiv A) ∧
      IsEquivariant (𝒲.sum A 𝒲.zero).obj A.obj (GIsoCat.rightUnitorEquiv A) := by
  have := Module.finrank_zero_iff.1 𝒲.chosenZero.finrank_eq_zero
  refine ⟨fun g x => ?_, fun g x => ?_, fun g x => ?_, fun g x => ?_⟩
  · induction x using ((𝒲.chosenSum A B).isOrthSum).induction with
    | inl v =>
      rw [← (𝒲.chosenSum A B).inl_isEquivariant g v]
      simp only [GIsoCat.braidingEquiv, LinearIsometry.IsOrthSum.equiv_inl]
      exact (𝒲.chosenSum B A).inr_isEquivariant g v
    | inr w =>
      rw [← (𝒲.chosenSum A B).inr_isEquivariant g w]
      simp only [GIsoCat.braidingEquiv, LinearIsometry.IsOrthSum.equiv_inr]
      exact (𝒲.chosenSum B A).inl_isEquivariant g w
    | add x y hx hy => simp only [map_add, hx, hy]
  · induction x using ((𝒲.chosenSum (𝒲.sum A B) C).isOrthSum).induction with
    | inl y =>
      induction y using ((𝒲.chosenSum A B).isOrthSum).induction with
      | inl a =>
        rw [← (𝒲.chosenSum (𝒲.sum A B) C).inl_isEquivariant g,
          ← (𝒲.chosenSum A B).inl_isEquivariant g]
        simp only [GIsoCat.assocEquiv, LinearIsometry.IsOrthSum.equiv_inl,
          LinearIsometry.IsOrthSum.isometry_inl]
        exact (𝒲.chosenSum A (𝒲.sum B C)).inl_isEquivariant g a
      | inr b =>
        rw [← (𝒲.chosenSum (𝒲.sum A B) C).inl_isEquivariant g,
          ← (𝒲.chosenSum A B).inr_isEquivariant g]
        simp only [GIsoCat.assocEquiv, LinearIsometry.IsOrthSum.equiv_inl,
          LinearIsometry.IsOrthSum.isometry_inr, LinearIsometry.coe_comp, Function.comp_apply]
        rw [(𝒲.chosenSum B C).inl_isEquivariant g]
        exact (𝒲.chosenSum A (𝒲.sum B C)).inr_isEquivariant g _
      | add x y hx hy => simp only [map_add, hx, hy]
    | inr c =>
      rw [← (𝒲.chosenSum (𝒲.sum A B) C).inr_isEquivariant g]
      simp only [GIsoCat.assocEquiv, LinearIsometry.IsOrthSum.equiv_inr,
        LinearIsometry.coe_comp, Function.comp_apply]
      rw [(𝒲.chosenSum B C).inr_isEquivariant g]
      exact (𝒲.chosenSum A (𝒲.sum B C)).inr_isEquivariant g _
    | add x y hx hy => simp only [map_add, hx, hy]
  · induction x using ((𝒲.chosenSum 𝒲.zero A).isOrthSum).induction with
    | inl z => simp only [Subsingleton.elim z 0, map_zero]
    | inr a =>
      rw [← (𝒲.chosenSum 𝒲.zero A).inr_isEquivariant g]
      simp only [GIsoCat.leftUnitorEquiv, LinearIsometry.IsOrthSum.equiv_inr,
        LinearIsometry.id_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  · induction x using ((𝒲.chosenSum A 𝒲.zero).isOrthSum).induction with
    | inl a =>
      rw [← (𝒲.chosenSum A 𝒲.zero).inl_isEquivariant g]
      simp only [GIsoCat.rightUnitorEquiv, LinearIsometry.IsOrthSum.equiv_inl,
        LinearIsometry.id_apply]
    | inr z => simp only [Subsingleton.elim z 0, map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]

end SphereSmash

end UniverseSanity

end
