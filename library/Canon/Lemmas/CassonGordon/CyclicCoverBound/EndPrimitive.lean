/-
Primitive cohomology of an open piece with a primitively acyclic end.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.PrimitiveMayerVietoris
import Canon.Lemmas.Duality.OrientationPullback

/-!
# A piece with a primitively acyclic end

Let `U` be an open subset of a space `X`, invariant under a homeomorphism `g` of order `N`, and
suppose that off each compact subset `U` is the trace of an open neighbourhood `O` of its
complement with `U ∩ O` without primitive cohomology in degrees `1`, `2` and `3`.  Then on
primitive parts compact supports can be forgotten in the middle degrees: the primitive classes
supported in `U` are those of `U`, and for a `4`-manifold the degrees one and three are dual.

## Main results

* `CassonGordon.eq_zero_of_map_subsetInclusion`, `CassonGordon.le_map_classesIn`: degree two.
* `CassonGordon.finrank_primitive_one_eq_three`: degrees one and three.
* `CassonGordon.primitive_four_eq_bot`: degree four.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set CyclicCovering Module Submodule
  Polynomial

noncomputable section

namespace CassonGordon

variable {X : Type} [TopologicalSpace X]

/-- The class of a polynomial in the pull-back of a cocycle. -/
theorem exists_aeval_mk_eq {Z : Type} [TopologicalSpace Z] (f : C(Z, Z)) (a : ℚ[X]) {k : ℕ}
    {φ : singularCochain Z ℚ k} (hφ : φ ∈ singularCocyclesB ℚ Z ℚ k) :
    ∃ h : aeval (singularCochainMap ℚ ℚ k f : Module.End ℚ _) a φ ∈ singularCocyclesB ℚ Z ℚ k,
      aeval (singularCohomologyB.map ℚ ℚ k f : Module.End ℚ _) a (Submodule.Quotient.mk ⟨φ, hφ⟩) =
        (Submodule.Quotient.mk ⟨_, h⟩ : singularCohomologyB ℚ Z ℚ k) := by
  let S : Module.End ℚ (singularCocyclesB ℚ Z ℚ k) := singularCocycleMap ℚ ℚ k f
  have h1 : (aeval S a ⟨φ, hφ⟩ : singularCochain Z ℚ k) =
      aeval (singularCochainMap ℚ ℚ k f : Module.End ℚ _) a φ :=
    apply_aeval_of_comm (T := S) (singularCocyclesB ℚ Z ℚ k).subtype (fun _ => rfl) a ⟨φ, hφ⟩
  refine ⟨h1 ▸ (aeval S a ⟨φ, hφ⟩).2, ?_⟩
  refine (apply_aeval_of_comm (T := S)
    ((singularCoboundariesB ℚ Z ℚ k).submoduleOf (singularCocyclesB ℚ Z ℚ k)).mkQ
    (fun _ => rfl) a ⟨φ, hφ⟩).symm.trans (congrArg Submodule.Quotient.mk (Subtype.ext h1))

/-- One polynomial projects every endomorphism of order `N` onto its primitive part. -/
theorem exists_projection {N : ℕ} (hN : 0 < N) :
    ∃ a : ℚ[X], ∀ {V : Type} [AddCommGroup V] [Module ℚ V] (T : Module.End ℚ V), T ^ N = 1 →
      ∀ x, aeval T a x ∈ primitivePart N T ∧ (x ∈ primitivePart N T → aeval T a x = x) := by
  obtain ⟨Ψ, hΨ, c, d, hcd⟩ := exists_cyclotomic_mul_eq (N := N) hN
  refine ⟨d * Ψ, fun T hT x => ⟨?_, fun hx => ?_⟩⟩
  · rw [primitivePart, LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul,
      show cyclotomic N ℚ * (d * Ψ) = d * (X ^ N - 1) by rw [← hΨ]; ring, map_mul, map_sub,
      map_pow, aeval_X, map_one, hT, sub_self, mul_zero, LinearMap.zero_apply]
  · rw [primitivePart, LinearMap.mem_ker] at hx
    have h := congrArg (fun q : ℚ[X] => aeval T q x) hcd
    simp only [map_add, LinearMap.add_apply, map_one, Module.End.one_apply] at h
    rwa [map_mul (aeval T) c, Module.End.mul_apply, hx, map_zero, zero_add] at h

/-- The action on cohomology with compact support of a homeomorphism of finite order has finite
order. -/
theorem compactSupportCohomologyMap_pow_eq_one {M : Type} [TopologicalSpace M] {g : M ≃ₜ M}
    {N : ℕ} (hgN : ∀ x, (g : M → M)^[N] x = x) (k : ℕ) :
    compactSupportCohomologyMap k g ^ N = 1 := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨φ, hφ, rfl⟩ := Subquotient.exists_mk y
  have h := Subquotient.aeval_map_mk (singularCochainMap ℚ ℚ k (g : C(M, M)))
    (singularCochainMap_mem_compactSupportCocycles_univ g)
    (fun φ _ hφ => singularCochainMap_mem_compactSupportCoboundaries_univ g φ hφ)
    (X ^ N : ℚ[X]) hφ
  have hpow : (singularCochainMap ℚ ℚ k (g : C(M, M)) : Module.End ℚ _) ^ N = 1 := by
    refine LinearMap.ext fun ψ => funext fun σ => ?_
    have hm : ∀ m, ((singularCochainMap ℚ ℚ k (g : C(M, M)) : Module.End ℚ _) ^ m) ψ σ =
        ψ (singularSimplexMap k ⟨(g : M → M)^[m], g.continuous.iterate m⟩ σ) := fun m => by
      induction m generalizing σ with
      | zero => exact congrArg ψ (SingularSimplex.ext_toMap fun _ => rfl)
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply, singularCochainMap_apply, ih]
        exact congrArg ψ (SingularSimplex.ext_toMap fun t =>
          (Function.iterate_succ_apply g m _).symm)
    rw [hm, Module.End.one_apply]
    exact congrArg ψ (SingularSimplex.ext_toMap fun t => hgN _)
  simp only [map_pow, aeval_X] at h
  rw [show compactSupportCohomologyMap k g = Subquotient.map _ _ _ from rfl, h,
    Module.End.one_apply]
  exact Subquotient.mk_congr _ (by rw [hpow, Module.End.one_apply])

/-- A cocycle of `X` whose class dies on an open set which together with `U` covers the space is
cohomologous to one with compact support in `U`. -/
theorem mem_classesIn_of_map_eq_zero [T2Space X] [CompactSpace X] {U W : Set X} (hW : IsOpen W)
    (hUW : U ∪ W = univ) {k : ℕ} {x : singularCohomologyB ℚ X ℚ (k + 1)}
    (hx : singularCohomologyB.map ℚ ℚ (k + 1) (subsetInclusion W) x = 0) :
    x ∈ classesIn U (k + 1) := by
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := singularCohomologyB.exists_mk_eq x
  rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_zero_iff,
    mem_singularCoboundaries_succ_iff] at hx
  obtain ⟨a, ha⟩ := hx
  let η : singularCochain X ℚ k := extendByZero W a
  have hv : IsVanishingOn (φ - singularCoboundary ℚ X ℚ k η) W := by
    rw [isVanishingOn_iff_restriction_eq_zero (R := ℚ), map_sub,
      singularCochainMap_singularCoboundary, singularCochainMap_subsetInclusion_extendByZero, ha,
      coe_singularCocycleMap, sub_self]
  have hc : φ - singularCoboundary ℚ X ℚ k η ∈ compactSupportCocycles U (k + 1) := by
    refine mem_compactSupportCocycles.2 ⟨⟨Wᶜ, hW.isClosed_compl.isCompact, fun y hy => ?_,
      by rwa [compl_compl]⟩, ?_⟩
    · exact ((hUW.symm ▸ mem_univ y : y ∈ U ∪ W)).resolve_right hy
    · rw [map_sub, mem_singularCocycles_iff.1 hφ, singularCoboundary_sq_apply, sub_zero]
  have h : cocycleClass (show φ - singularCoboundary ℚ X ℚ k η ∈ singularCocyclesB ℚ X ℚ (k + 1)
      from hc.2) = cocycleClass hφ :=
    singularCohomologyB.mk_eq_mk_iff.2 (mem_singularCoboundaries_succ_iff.2 ⟨-η, by
      rw [map_neg]
      exact (sub_sub_cancel_left φ _).symm⟩)
  rw [show (Submodule.Quotient.mk ⟨φ, hφ⟩ : singularCohomologyB ℚ X ℚ (k + 1)) = cocycleClass hφ
    from rfl, ← h]
  exact mk_mem_classesIn hc

variable (g : X ≃ₜ X) {N : ℕ} (hN : 0 < N) (hgN : ∀ x, (g : X → X)^[N] x = x) {U : Set X}
  {gU : C(↥U, ↥U)} (hgUval : ∀ y, (gU y : X) = g y)

/-- A set has, off every compact subset, an end without primitive cohomology in degrees one, two
and three, cut out by an invariant open set. -/
def HasAcyclicEnd (N : ℕ) (U : Set X) : Prop :=
  ∀ K : Set X, IsCompact K → K ⊆ U → ∃ O : Set X, IsOpen O ∧ Uᶜ ⊆ O ∧ Disjoint K O ∧
    ∃ gc : C(↥(U ∩ O), ↥(U ∩ O)), (∀ y, (gc y : X) = g y) ∧ (∀ y, (g : X → X) y ∈ O ↔ y ∈ O) ∧
      ∀ k, 1 ≤ k → k ≤ 3 → primitivePart N (singularCohomologyB.map ℚ ℚ k gc) = ⊥

variable {g}

include hN hgN hgUval in
/-- **Degree two, injectivity.**  A primitive class supported in `U` which is zero on `U` is
zero. -/
theorem eq_zero_of_map_subsetInclusion (hend : HasAcyclicEnd g N U) (hU : IsOpen U)
    {x : singularCohomologyB ℚ X ℚ 2} (hxU : x ∈ classesIn U 2)
    (hx : x ∈ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))))
    (h : singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U) x = 0) : x = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := exists_mk_eq_of_mem_classesIn hxU
  obtain ⟨K, hK, hKU, hφK⟩ := hφ.1
  obtain ⟨O, hO, hUO, hKO, gc, hgc, hgO, hacy⟩ := hend K hK hKU
  have hcov : U ∪ O = univ := eq_univ_of_forall fun y => (em (y ∈ U)).elim Or.inl fun h => Or.inr (hUO h)
  have h0 : singularCohomologyB.map ℚ ℚ 2 (subsetInclusion O)
      (cocycleClass (show φ ∈ singularCocyclesB ℚ X ℚ 2 from hφ.2)) = 0 :=
    singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ_iff.2 ⟨0, by
      rw [map_zero]
      exact ((isVanishingOn_iff_restriction_eq_zero (R := ℚ) φ).1
        (hφK.mono fun y hy hyK => hKO.ne_of_mem hyK hy rfl)).symm⟩)
  obtain ⟨δ, hδ⟩ := exists_mayerVietorisConnecting hU hO hcov 1
  obtain ⟨c, hc⟩ := IsMayerVietorisLift.exists_right _ h h0
  let gO : C(↥O, ↥O) := ⟨fun y => ⟨g y, (hgO y).2 y.2⟩,
    (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hδg : ∀ b, δ (singularCohomologyB.map ℚ ℚ 1 gc b) =
      singularCohomologyB.map ℚ ℚ 2 (g : C(X, X)) (δ b) := fun b =>
    (hδ _ _).1 (((hδ b _).2 rfl).map (g : C(X, X)) gU gO gc (ContinuousMap.ext hgUval)
      (ContinuousMap.ext fun _ => rfl)
      (ContinuousMap.ext fun z => Subtype.ext ((hgUval _).trans (hgc z).symm))
      (ContinuousMap.ext fun z => Subtype.ext (hgc z).symm))
  have hgcN : ∀ y, (gc : ↥(U ∩ O) → ↥(U ∩ O))^[N] y = y := fun y =>
    Subtype.ext (((Function.Semiconj.iterate_right (f := Subtype.val) hgc N).eq y).trans (hgN _))
  have hmem : cocycleClass (show φ ∈ singularCocyclesB ℚ X ℚ 2 from hφ.2) ∈
      (primitivePart N (singularCohomologyB.map ℚ ℚ 1 gc)).map δ := by
    rw [← primitivePart_inf_range hN (map_pow_eq_one hgcN 1) δ hδg]
    exact ⟨hx, c, (hδ _ _).1 hc⟩
  rwa [hacy 1 le_rfl (by decide), Submodule.map_bot, Submodule.mem_bot] at hmem

include hN hgN hgUval in
/-- **Degree two, surjectivity.**  The primitive classes of degree two of `U` are the restrictions
of primitive classes supported in `U`. -/
theorem le_map_classesIn [T2Space X] [CompactSpace X] (hend : HasAcyclicEnd g N U) (hU : IsOpen U)
    (hgU : g ⁻¹' U = U) :
    primitivePart N (singularCohomologyB.map ℚ ℚ 2 gU) ≤
      (classesIn U 2 ⊓ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X)))).map
        (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U)) := by
  intro y hy
  obtain ⟨O, hO, hUO, -, gc, hgc, -, hacy⟩ := hend ∅ isCompact_empty (empty_subset U)
  have hcov : U ∪ O = univ := eq_univ_of_forall fun z => (em (z ∈ U)).elim Or.inl fun h => Or.inr (hUO h)
  have h0 : singularCohomologyB.map ℚ ℚ 2 (inclusionMap Set.inter_subset_left :
      C(↥(U ∩ O), ↥U)) y = 0 :=
    (Submodule.mem_bot ℚ).1 <| hacy 2 (by decide) (by decide) ▸
      apply_mem_primitivePart _ (map_map_comm
        (fun z => (Subtype.ext ((hgc z).trans (hgUval (Set.inclusion Set.inter_subset_left z)).symm) :
          Set.inclusion Set.inter_subset_left (gc z) = gU (Set.inclusion Set.inter_subset_left z))) 2)
        hy
  obtain ⟨γ, hγU, hγO⟩ := singularCohomologyB.exists_map_eq_of_openCover hU hO hcov y
    (0 : singularCohomologyB ℚ ↥O ℚ 2) (h0.trans (map_zero _).symm)
  obtain ⟨e, b, he⟩ := exists_primitivePart_add hN (map_pow_eq_one (f := (g : C(X, X))) hgN 2)
  have hgUN : ∀ z, (gU : ↥U → ↥U)^[N] z = z := fun z =>
    Subtype.ext (((Function.Semiconj.iterate_right (f := Subtype.val) hgUval N).eq z).trans (hgN _))
  refine ⟨aeval (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X)) : Module.End ℚ _) e γ,
    ⟨aeval_mem_classesIn g hgU e (mem_classesIn_of_map_eq_zero hO hcov hγO), (he γ).1⟩, ?_⟩
  -- the projection of the extension still extends `y`
  have h1 : singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U)
      (aeval (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X)) : Module.End ℚ _) (cyclotomic N ℚ)
        (aeval (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X)) : Module.End ℚ _) b γ)) = 0 := by
    rw [apply_aeval_of_comm _ (map_map_comm hgUval 2), apply_aeval_of_comm _ (map_map_comm hgUval 2),
      hγU, aeval_aeval_comm]
    rw [show aeval (singularCohomologyB.map ℚ ℚ 2 gU : Module.End ℚ _) (cyclotomic N ℚ) y = 0
      from hy, map_zero]
  have h2 := congrArg (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U)) (he γ).2.1
  rw [map_add, h1, add_zero, hγU] at h2
  exact h2.symm

section Degrees

variable {n : ℕ} {O : singularChain X n → X → Prop} {gU' : ↥U ≃ₜ ↥U} (hgU' : ∀ y, gU' y = gU y)

include hgUval hgU' in
/-- The restriction of an orientation preserving homeomorphism to an open invariant set keeps the
orientation pulled back. -/
theorem mapsOrientation_restrict (hgO : MapsOrientation (g.symm : C(X, X)) O O) :
    MapsOrientation (gU'.symm : C(↥U, ↥U)) (pullbackOrientation (subsetInclusion U) O)
      (pullbackOrientation (subsetInclusion U) O) := by
  refine mapsOrientation_pullbackOrientation_of_forall gU'.symm.injective gU'.symm.isOpenMap
    (fun x x' h => congrArg Subtype.val (gU'.symm.injective (Subtype.ext h))) fun z y h => ?_
  have he : ∀ y : ↥U, ((gU'.symm y : ↥U) : X) = g.symm y := fun y => by
    apply g.injective
    rw [g.apply_symm_apply, ← hgUval, ← hgU', gU'.apply_symm_apply]
  have h1 := hgO _ _ h
  rw [← singularChainPush_comp] at h1 ⊢
  rw [show (subsetInclusion U).comp (gU'.symm : C(↥U, ↥U)) =
    (g.symm : C(X, X)).comp (subsetInclusion U) from ContinuousMap.ext he]
  convert h1 using 1
  exact he y

end Degrees

variable [T2Space X] [CompactSpace X] {O : singularChain X 4 → X → Prop} {gU' : ↥U ≃ₜ ↥U}
  (hgU' : ∀ y, gU' y = gU y)

include hN hgN hgUval hgU' in
/-- **Degrees one and three.**  The primitive parts of `H¹(U)` and `H³(U)` have the same
dimension. -/
theorem finrank_primitive_one_eq_three (hO : IsOrientation O)
    (hgO : MapsOrientation (g.symm : C(X, X)) O O) (hend : HasAcyclicEnd g N U) (hU : IsOpen U) :
    finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 gU)) =
      finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 3 gU)) := by
  obtain rfl : (gU' : C(↥U, ↥U)) = gU := ContinuousMap.ext hgU'
  have hUN : ∀ y, (gU' : ↥U → ↥U)^[N] y = y := fun y =>
    Subtype.ext (((Function.Semiconj.iterate_right (f := Subtype.val) hgUval N).eq y).trans (hgN _))
  let F : Subquotient (compactSupportCocycles (univ : Set ↥U) 3)
      (compactSupportCoboundaries univ 3) →ₗ[ℚ] singularCohomologyB ℚ ↥U ℚ 3 :=
    Subquotient.map LinearMap.id (fun _ hφ => hφ.2) fun φ _ hφ => by
      obtain ⟨η, -, hη⟩ := mem_compactSupportCoboundaries_succ.1 hφ
      exact mem_singularCoboundaries_succ_iff.2 ⟨η, hη⟩
  have hF : ∀ z, F (compactSupportCohomologyMap 3 gU' z) =
      singularCohomologyB.map ℚ ℚ 3 (gU' : C(↥U, ↥U)) (F z) := fun z => by
    obtain ⟨φ, hφ, rfl⟩ := Subquotient.exists_mk z
    rfl
  obtain ⟨a, ha⟩ := exists_projection (N := N) hN
  refine finrank_primitive_eq_of_forget (hO.pullback (show IsLocalHomeomorph (subsetInclusion U) from
      hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph)) gU'
    (mapsOrientation_restrict hgUval hgU' hgO) hN hUN F hF (fun z hz h0 => ?_) fun z hz => ?_
  · -- a primitive class dying without supports dies with them
    obtain ⟨φ, hφ, rfl⟩ := Subquotient.exists_mk z
    obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1
      (show (Submodule.Quotient.mk ⟨φ, hφ.2⟩ : singularCohomologyB ℚ ↥U ℚ 3) = 0 from h0))
    obtain ⟨K, hK, -, hφK⟩ := hφ.1
    obtain ⟨W, hW, hUW, hKW, gc, hgc, -, hacy⟩ := hend _ (hK.image continuous_subtype_val)
      (image_subset_iff.2 fun y _ => y.2)
    let j : C(↥(U ∩ W), ↥U) := inclusionMap Set.inter_subset_left
    have hjg : (gU' : C(↥U, ↥U)).comp j = j.comp gc :=
      ContinuousMap.ext fun y => Subtype.ext ((hgUval _).trans (hgc y).symm)
    have hgcN : ∀ y, (gc : ↥(U ∩ W) → ↥(U ∩ W))^[N] y = y := fun y =>
      Subtype.ext (((Function.Semiconj.iterate_right (f := Subtype.val) hgc N).eq y).trans (hgN _))
    have hjφ : singularCochainMap ℚ ℚ 3 j φ = 0 := funext fun σ => hφK _ fun t ht =>
      hKW.ne_of_mem ⟨_, ht, rfl⟩ (SingularSimplex.toMap σ t).2.2 rfl
    have hc : singularCochainMap ℚ ℚ 2 j η ∈ singularCocyclesB ℚ ↥(U ∩ W) ℚ 2 := by
      rw [mem_singularCocycles_iff, ← singularCochainMap_singularCoboundary, hη, hjφ]
    -- a projection which fixes the class
    have hfixz : aeval (compactSupportCohomologyMap 3 gU') a (Subquotient.mk hφ) =
        Subquotient.mk hφ := (ha _ (compactSupportCohomologyMap_pow_eq_one hUN 3) _).2 hz
    have hzero : aeval (singularCohomologyB.map ℚ ℚ 2 gc : Module.End ℚ _) a
        (Submodule.Quotient.mk ⟨_, hc⟩ : singularCohomologyB ℚ ↥(U ∩ W) ℚ 2) = 0 :=
      (Submodule.mem_bot ℚ).1 (hacy 2 (by decide) (by decide) ▸
        (ha _ (map_pow_eq_one hgcN 2) _).1)
    obtain ⟨hc', hc''⟩ := exists_aeval_mk_eq gc a hc
    obtain ⟨μ, hμ⟩ := mem_singularCoboundaries_succ_iff.1
      (singularCohomologyB.mk_eq_zero_iff.1 (hc''.symm.trans hzero))
    -- a primitive with compact support
    let μ' : singularCochain ↥U ℚ 1 :=
      singularCochainMap ℚ ℚ 1 (subsetInclusion U) (extendByZero (U ∩ W) μ)
    let η' := aeval (singularCochainMap ℚ ℚ 2 (gU' : C(↥U, ↥U)) : Module.End ℚ _) a η -
      singularCoboundary ℚ ↥U ℚ 1 μ'
    have hη' : singularCochainMap ℚ ℚ 2 j η' = 0 := by
      rw [map_sub, apply_aeval_of_comm (T' := singularCochainMap ℚ ℚ 2 gc) _ (fun x => by
          rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCochainMap_comp,
            ← singularCochainMap_comp, hjg]),
        singularCochainMap_singularCoboundary, singularCochainMap_inclusionMap_subsetInclusion,
        singularCochainMap_subsetInclusion_extendByZero, hμ, sub_self]
    rw [← hfixz]
    refine (Subquotient.aeval_map_mk _ _ _ a hφ).trans ((Subquotient.mk_eq_zero_iff _).2 (mem_compactSupportCoboundaries_succ.2
      ⟨η', ⟨Subtype.val ⁻¹' Wᶜ, ?_, subset_univ _, fun σ hσ => ?_⟩, ?_⟩))
    · rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_right.2 (compl_subset_comm.1 hUW)]
      exact hW.isClosed_compl.isCompact
    · have hσW : ∀ t, SingularSimplex.toMap
          (singularSimplexMap 2 (subsetInclusion U) σ) t ∈ U ∩ W :=
        fun t => ⟨(SingularSimplex.toMap σ t).2, not_not.1 (hσ t)⟩
      have h1 := congrFun hη' (restrictSimplex _ hσW)
      refine Eq.trans ?_ h1
      exact congrArg η' (SingularSimplex.ext_toMap fun t => Subtype.ext
        (toMap_restrictSimplex _ hσW t).symm)
    · rw [map_sub, singularCoboundary_sq_apply, sub_zero]
      refine (apply_aeval_of_comm (T := singularCochainMap ℚ ℚ 2 (gU' : C(↥U, ↥U)))
        (T' := singularCochainMap ℚ ℚ 3 (gU' : C(↥U, ↥U))) (singularCoboundary ℚ ↥U ℚ 2)
        (fun x => (singularCochainMap_singularCoboundary ℚ ℚ 2 _ x).symm) a η).trans ?_
      rw [hη]
  · -- every primitive class has compact support
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := singularCohomologyB.exists_mk_eq z
    obtain ⟨W, hW, hUW, -, gc, hgc, -, hacy⟩ := hend ∅ isCompact_empty (empty_subset U)
    let j : C(↥(U ∩ W), ↥U) := inclusionMap Set.inter_subset_left
    have h0 : singularCohomologyB.map ℚ ℚ 3 j (Submodule.Quotient.mk ⟨φ, hφ⟩) = 0 :=
      (Submodule.mem_bot ℚ).1 <| hacy 3 (by decide) le_rfl ▸ apply_mem_primitivePart _
        (map_map_comm (fun y => (Subtype.ext ((hgc y).trans (hgUval (j y)).symm) :
          j (gc y) = gU' (j y))) 3) hz
    obtain ⟨μ, hμ⟩ :=
      mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1 h0)
    let μ' : singularCochain ↥U ℚ 2 :=
      singularCochainMap ℚ ℚ 2 (subsetInclusion U) (extendByZero (U ∩ W) μ)
    have hφ' : singularCochainMap ℚ ℚ 3 j (φ - singularCoboundary ℚ ↥U ℚ 2 μ') = 0 := by
      rw [map_sub, singularCochainMap_singularCoboundary,
        singularCochainMap_inclusionMap_subsetInclusion,
        singularCochainMap_subsetInclusion_extendByZero, hμ, coe_singularCocycleMap, sub_self]
    have hc : φ - singularCoboundary ℚ ↥U ℚ 2 μ' ∈ compactSupportCocycles (univ : Set ↥U) 3 := by
      refine mem_compactSupportCocycles.2
        ⟨⟨Subtype.val ⁻¹' Wᶜ, ?_, subset_univ _, fun σ hσ => ?_⟩, ?_⟩
      · rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
          inter_eq_right.2 (compl_subset_comm.1 hUW)]
        exact hW.isClosed_compl.isCompact
      · have hσW : ∀ t, SingularSimplex.toMap
            (singularSimplexMap 3 (subsetInclusion U) σ) t ∈ U ∩ W :=
          fun t => ⟨(SingularSimplex.toMap σ t).2, not_not.1 (hσ t)⟩
        refine Eq.trans ?_ (congrFun hφ' (restrictSimplex _ hσW))
        exact congrArg _ (SingularSimplex.ext_toMap fun t => Subtype.ext
          (toMap_restrictSimplex _ hσW t).symm)
      · rw [map_sub, mem_singularCocycles_iff.1 hφ, singularCoboundary_sq_apply, sub_zero]
    have hFy : F (Subquotient.mk hc) = Submodule.Quotient.mk ⟨φ, hφ⟩ :=
      singularCohomologyB.mk_eq_mk_iff.2 (mem_singularCoboundaries_succ_iff.2 ⟨-μ', by
        rw [map_neg]
        exact (sub_sub_cancel_left φ _).symm⟩)
    refine ⟨aeval (compactSupportCohomologyMap 3 gU') a (Subquotient.mk hc),
      (ha _ (compactSupportCohomologyMap_pow_eq_one hUN 3) _).1, ?_⟩
    rw [apply_aeval_of_comm F hF, hFy]
    exact (ha _ (map_pow_eq_one (f := (gU' : C(↥U, ↥U))) hUN 3) _).2 hz

include hN hgN hgUval hgU' in
omit [CompactSpace X] in
/-- **Degree four.**  If `H⁰(U)` has no primitive part, neither has `H⁴(U)`. -/
theorem primitive_four_eq_bot (hO : IsOrientation O)
    (hgO : MapsOrientation (g.symm : C(X, X)) O O) (hU : IsOpen U)
    (h0 : primitivePart N (singularCohomologyB.map ℚ ℚ 0 gU) = ⊥) :
    primitivePart N (singularCohomologyB.map ℚ ℚ 4 gU) = ⊥ := by
  obtain rfl : (gU' : C(↥U, ↥U)) = gU := ContinuousMap.ext hgU'
  have hUN : ∀ y, (gU' : ↥U → ↥U)^[N] y = y := fun y =>
    Subtype.ext (((Function.Semiconj.iterate_right (f := Subtype.val) hgUval N).eq y).trans (hgN _))
  have hOU := hO.pullback (show IsLocalHomeomorph (subsetInclusion U) from
    hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
  let P := Oriented.cohomologyCupPairing hOU (show 4 + 0 = 4 from rfl)
  have hTc := compactSupportCohomologyMap_pow_eq_one (g := gU') hUN 0
  have hP : ∀ x y, P (singularCohomologyB.map ℚ ℚ 4 (gU' : C(↥U, ↥U)) x)
      (compactSupportCohomologyMap 0 gU' y) = P x y :=
    Oriented.cohomologyCupPairing_map hOU rfl gU' (mapsOrientation_restrict hgUval hgU' hgO)
  obtain ⟨e, b, he⟩ := exists_primitivePart_add hN hTc
  rw [Submodule.eq_bot_iff]
  intro x hx
  refine (injective_iff_map_eq_zero P).1
    (Oriented.cohomologyCupPairing_injective hOU (by decide) rfl) x (LinearMap.ext fun y => ?_)
  rw [(he y).2.1, map_add, LinearMap.zero_apply,
    apply_aeval_eq_zero hN P (map_pow_eq_one (f := (gU' : C(↥U, ↥U))) hUN 4) hP hx, add_zero]
  -- forgetting the supports is injective in degree zero
  let F : Subquotient (compactSupportCocycles (univ : Set ↥U) 0)
      (compactSupportCoboundaries univ 0) →ₗ[ℚ] singularCohomologyB ℚ ↥U ℚ 0 :=
    Subquotient.map LinearMap.id (fun _ hφ => hφ.2) fun _ _ hφ =>
      mem_singularCoboundaries_zero_iff.2 (mem_compactSupportCoboundaries_zero.1 hφ)
  have hF : ∀ z, F (compactSupportCohomologyMap 0 gU' z) =
      singularCohomologyB.map ℚ ℚ 0 (gU' : C(↥U, ↥U)) (F z) := fun z => by
    obtain ⟨φ, hφ, rfl⟩ := Subquotient.exists_mk z
    rfl
  have h := apply_mem_primitivePart F hF (he y).1
  rw [h0, Submodule.mem_bot] at h
  obtain ⟨φ, hφ, hφe⟩ := Subquotient.exists_mk
    (aeval (compactSupportCohomologyMap 0 gU') e y)
  rw [← hφe] at h ⊢
  rw [(Subquotient.mk_eq_zero_iff hφ).2 (mem_compactSupportCoboundaries_zero.2
    (mem_singularCoboundaries_zero_iff.1 (singularCohomologyB.mk_eq_zero_iff.1 h))), map_zero]

end CassonGordon
