/-
Primitive cohomology of an open piece whose end has primitive cohomology in degree two.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.EndPrimitive

/-!
# The defect of an end

Let an invariant open piece `U` of a closed oriented 4-manifold have, off every compact set, an
end whose primitive cohomology has dimension at most `η` in degree two and vanishes in degree
three.  The primitive classes of degree two of `U` which are not carried by compact sets and those
of degree three with compact supports which die without them are both seen in the degree two of
the end, the second ones modulo the first: the primitive parts of degrees one and two of `U` have
together at most the dimension of degree three, of the classes supported in `U`, and `η`.

## Main definitions

* `CassonGordon.HasPrimitiveEnd g N η U`.

## Main results

* `CassonGordon.mem_map_classesIn_of_map_end_eq_zero`.
* `CassonGordon.finrank_primitive_one_add_two_le`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set CyclicCovering Module Submodule
  Polynomial

noncomputable section

namespace CassonGordon

variable {X : Type} [TopologicalSpace X]

/-- A set has, off every compact subset, an end cut out by an invariant open set, with primitive
cohomology of dimension at most `η` in degree two and none in degree three. -/
def HasPrimitiveEnd (g : X ≃ₜ X) (N η : ℕ) (U : Set X) : Prop :=
  ∀ K : Set X, IsCompact K → K ⊆ U → ∃ O : Set X, IsOpen O ∧ Uᶜ ⊆ O ∧ Disjoint K O ∧
    ∃ gc : C(↥(U ∩ O), ↥(U ∩ O)), (∀ y, (gc y : X) = g y) ∧ (∀ y, (g : X → X) y ∈ O ↔ y ∈ O) ∧
      FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 2 gc)) ∧
      finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 2 gc)) ≤ η ∧
      primitivePart N (singularCohomologyB.map ℚ ℚ 3 gc) = ⊥

/-- An acyclic end is an end without defect. -/
theorem HasAcyclicEnd.hasPrimitiveEnd {g : X ≃ₜ X} {N : ℕ} {U : Set X}
    (h : HasAcyclicEnd g N U) : HasPrimitiveEnd g N 0 U := fun K hK hKU => by
  obtain ⟨O, hO, hUO, hKO, gc, hgc, hgO, hacy⟩ := h K hK hKU
  refine ⟨O, hO, hUO, hKO, gc, hgc, hgO, ?_, ?_, hacy 3 (by decide) le_rfl⟩
  · rw [hacy 2 (by decide) (by decide)]
    infer_instance
  · rw [hacy 2 (by decide) (by decide), finrank_bot]

variable {g : X ≃ₜ X} {N : ℕ} (hN : 0 < N) (hgN : ∀ x, (g : X → X)^[N] x = x) {U : Set X}
  {gU : C(↥U, ↥U)} (hgUval : ∀ y, (gU y : X) = g y)
  [T2Space X] [CompactSpace X]

include hN hgN hgUval in
/-- A primitive class of `U` which dies on an end is the restriction of a primitive class
supported in `U`. -/
theorem mem_map_classesIn_of_map_end_eq_zero (hU : IsOpen U) (hgU : g ⁻¹' U = U) {O : Set X}
    (hO : IsOpen O) (hUO : Uᶜ ⊆ O) {y : singularCohomologyB ℚ ↥U ℚ 2}
    (hy : y ∈ primitivePart N (singularCohomologyB.map ℚ ℚ 2 gU))
    (h0 : singularCohomologyB.map ℚ ℚ 2
      (inclusionMap Set.inter_subset_left : C(↥(U ∩ O), ↥U)) y = 0) :
    y ∈ (classesIn U 2 ⊓ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X)))).map
      (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U)) := by
  have hcov : U ∪ O = univ :=
    eq_univ_of_forall fun z => (em (z ∈ U)).elim Or.inl fun h => Or.inr (hUO h)
  obtain ⟨γ, hγU, hγO⟩ := singularCohomologyB.exists_map_eq_of_openCover hU hO hcov y
    (0 : singularCohomologyB ℚ ↥O ℚ 2) (h0.trans (map_zero _).symm)
  obtain ⟨e, b, he⟩ := exists_primitivePart_add hN (map_pow_eq_one (f := (g : C(X, X))) hgN 2)
  refine ⟨aeval (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X)) : Module.End ℚ _) e γ,
    ⟨aeval_mem_classesIn g hgU e (mem_classesIn_of_map_eq_zero hO hcov hγO), (he γ).1⟩, ?_⟩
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

variable {O' : singularChain X 4 → X → Prop} {gU' : ↥U ≃ₜ ↥U} (hgU' : ∀ y, gU' y = gU y)

include hN hgN hgUval hgU' in
/-- **The defect of the end.**  See the module docstring. -/
theorem finrank_primitive_one_add_two_le (hO' : IsOrientation O')
    (hgO' : MapsOrientation (g.symm : C(X, X)) O' O') {η : ℕ} (hend : HasPrimitiveEnd g N η U)
    (hU : IsOpen U) (hgU : g ⁻¹' U = U)
    [FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 gU))]
    [FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 3 gU))] :
    FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 2 gU)) ∧
      finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 gU)) +
          finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 2 gU)) ≤
        finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 3 gU)) +
          finrank ℚ ((classesIn U 2 ⊓
            primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X)))).map
              (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U))) + η := by
  obtain rfl : (gU' : C(↥U, ↥U)) = gU := ContinuousMap.ext hgU'
  have hUN : ∀ y, (gU' : ↥U → ↥U)^[N] y = y := fun y =>
    Subtype.ext (((Function.Semiconj.iterate_right (f := Subtype.val) hgUval N).eq y).trans (hgN _))
  have : FiniteDimensional ℚ (singularCohomologyB ℚ X ℚ 2) :=
    Oriented.finiteDimensional_middle hO' (by decide) rfl
  set P1 := primitivePart N (singularCohomologyB.map ℚ ℚ 1 (gU' : C(↥U, ↥U)))
  set P2 := primitivePart N (singularCohomologyB.map ℚ ℚ 2 (gU' : C(↥U, ↥U)))
  set P3 := primitivePart N (singularCohomologyB.map ℚ ℚ 3 (gU' : C(↥U, ↥U)))
  set A' := (classesIn U 2 ⊓ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X)))).map
    (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U))
  -- the classes of degree two through one end
  have part2 : ∀ {O : Set X}, IsOpen O → Uᶜ ⊆ O → ∀ (gc : C(↥(U ∩ O), ↥(U ∩ O))),
      (∀ y, (gc y : X) = g y) →
      FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 2 gc)) →
      FiniteDimensional ℚ P2 ∧ finrank ℚ P2 ≤ finrank ℚ A' + finrank ℚ
        (P2.map (singularCohomologyB.map ℚ ℚ 2
          (inclusionMap Set.inter_subset_left : C(↥(U ∩ O), ↥U)))) := by
    intro O hO hUO gc hgc hfd
    let r := singularCohomologyB.map ℚ ℚ 2
      (inclusionMap Set.inter_subset_left : C(↥(U ∩ O), ↥U))
    have hle : P2.map r ≤ primitivePart N (singularCohomologyB.map ℚ ℚ 2 gc) :=
      Submodule.map_le_iff_le_comap.2 fun y hy => apply_mem_primitivePart r (map_map_comm
        (fun z => (Subtype.ext ((hgc z).trans (hgUval (Set.inclusion Set.inter_subset_left z)).symm) :
          Set.inclusion Set.inter_subset_left (gc z) = gU' (Set.inclusion Set.inter_subset_left z))) 2) hy
    have hker : P2 ⊓ LinearMap.ker r ≤ A' := fun y hy =>
      mem_map_classesIn_of_map_end_eq_zero hN hgN hgUval hU hgU hO hUO hy.1 hy.2
    have : FiniteDimensional ℚ ↥(P2.map r) := Submodule.finiteDimensional_of_le hle
    have : FiniteDimensional ℚ ↥(P2 ⊓ LinearMap.ker r) := Submodule.finiteDimensional_of_le hker
    have hP2 : FiniteDimensional ℚ P2 := Module.Finite.iff_fg.2 <|
      Submodule.fg_of_fg_map_of_fg_inf_ker r (Module.Finite.iff_fg.1 inferInstance)
        (Module.Finite.iff_fg.1 inferInstance)
    refine ⟨hP2, ?_⟩
    rw [← finrank_map_add_finrank_inf_ker r P2, add_comm]
    exact Nat.add_le_add_right (Submodule.finrank_mono hker) _
  obtain ⟨O₀, hO₀, hUO₀, -, gc₀, hgc₀, -, hfd₀, hη₀, -⟩ := hend ∅ isCompact_empty (empty_subset U)
  obtain ⟨hP2, h20⟩ := part2 hO₀ hUO₀ gc₀ hgc₀ hfd₀
  refine ⟨hP2, ?_⟩
  rcases Nat.eq_zero_or_pos (finrank ℚ P1) with hP1 | hP1
  · rw [hP1, zero_add]
    have hle : finrank ℚ (P2.map (singularCohomologyB.map ℚ ℚ 2
        (inclusionMap Set.inter_subset_left : C(↥(U ∩ O₀), ↥U)))) ≤
        finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 2 gc₀)) :=
      Submodule.finrank_mono (Submodule.map_le_iff_le_comap.2 fun y hy =>
        apply_mem_primitivePart _ (map_map_comm
          (fun z => (Subtype.ext ((hgc₀ z).trans
            (hgUval (Set.inclusion Set.inter_subset_left z)).symm) :
            Set.inclusion Set.inter_subset_left (gc₀ z) =
              gU' (Set.inclusion Set.inter_subset_left z))) 2) hy)
    omega
  -- the classes of degree three with compact supports
  have hOU := hO'.pullback (show IsLocalHomeomorph (subsetInclusion U) from
    hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
  have hTc := compactSupportCohomologyMap_pow_eq_one (g := gU') hUN 3
  set P3c := primitivePart N (compactSupportCohomologyMap 3 gU')
  have hdual : finrank ℚ P1 = finrank ℚ P3c :=
    finrank_primitivePart_eq_of_pairing hN
      (Oriented.cohomologyCupPairing hOU (show 1 + 3 = 4 from rfl))
      (Oriented.cohomologyCupPairing_injective hOU (by decide) rfl)
      (Oriented.cohomologyCupPairing_surjective hOU (by decide) rfl)
      (map_pow_eq_one (f := (gU' : C(↥U, ↥U))) hUN 1) hTc
      (Oriented.cohomologyCupPairing_map hOU rfl gU' (mapsOrientation_restrict hgUval hgU' hgO'))
  have : FiniteDimensional ℚ P3c := Module.finite_of_finrank_pos (by omega)
  let F : Subquotient (compactSupportCocycles (univ : Set ↥U) 3)
      (compactSupportCoboundaries univ 3) →ₗ[ℚ] singularCohomologyB ℚ ↥U ℚ 3 :=
    Subquotient.map LinearMap.id (fun _ hφ => hφ.2) fun φ _ hφ => by
      obtain ⟨η, -, hη⟩ := mem_compactSupportCoboundaries_succ.1 hφ
      exact mem_singularCoboundaries_succ_iff.2 ⟨η, hη⟩
  have hF : ∀ z, F (compactSupportCohomologyMap 3 gU' z) =
      singularCohomologyB.map ℚ ℚ 3 (gU' : C(↥U, ↥U)) (F z) := fun z => by
    obtain ⟨φ, hφ, rfl⟩ := Subquotient.exists_mk z
    rfl
  have hF3 : finrank ℚ (P3c.map F) ≤ finrank ℚ P3 := Submodule.finrank_mono
    (Submodule.map_le_iff_le_comap.2 fun z hz => apply_mem_primitivePart F hF hz)
  -- a basis of those which die without supports, and one end for all of them
  let bz := Module.finBasis ℚ ↥(P3c ⊓ LinearMap.ker F)
  choose φ hφ hφz using fun i => Subquotient.exists_mk (bz i).1
  choose α hα using fun i => mem_singularCoboundaries_succ_iff.1
    (singularCohomologyB.mk_eq_zero_iff.1 (show (Submodule.Quotient.mk ⟨φ i, (hφ i).2⟩ :
      singularCohomologyB ℚ ↥U ℚ 3) = 0 from
        (congrArg F (hφz i)).trans (LinearMap.mem_ker.1 (bz i).2.2)))
  choose K hK hKU hφK using fun i => (hφ i).1
  obtain ⟨W, hW, hUW, hKW, gc, hgc, -, hfd, hη, -⟩ := hend (Subtype.val '' ⋃ i, K i)
    ((isCompact_iUnion hK).image continuous_subtype_val) (image_subset_iff.2 fun y _ => y.2)
  obtain ⟨-, h2⟩ := part2 hW hUW gc hgc hfd
  let j : C(↥(U ∩ W), ↥U) := inclusionMap Set.inter_subset_left
  have hjg : (gU' : C(↥U, ↥U)).comp j = j.comp gc :=
    ContinuousMap.ext fun y => Subtype.ext ((hgUval _).trans (hgc y).symm)
  have hgcN : ∀ y, (gc : ↥(U ∩ W) → ↥(U ∩ W))^[N] y = y := fun y =>
    Subtype.ext (((Function.Semiconj.iterate_right (f := Subtype.val) hgc N).eq y).trans (hgN _))
  obtain ⟨a, ha⟩ := exists_projection (N := N) hN
  have hjφ : ∀ i, singularCochainMap ℚ ℚ 3 j (φ i) = 0 := fun i => funext fun σ =>
    hφK i _ fun t ht => hKW.ne_of_mem ⟨_, mem_iUnion.2 ⟨i, ht⟩, rfl⟩
      (SingularSimplex.toMap σ t).2.2 rfl
  have hcy : ∀ i, singularCochainMap ℚ ℚ 2 j (α i) ∈ singularCocyclesB ℚ ↥(U ∩ W) ℚ 2 :=
    fun i => by rw [mem_singularCocycles_iff, ← singularCochainMap_singularCoboundary, hα, hjφ]
  set Pend := primitivePart N (singularCohomologyB.map ℚ ℚ 2 gc)
  let cls : _ → singularCohomologyB ℚ ↥(U ∩ W) ℚ 2 :=
    fun i => Submodule.Quotient.mk ⟨_, hcy i⟩
  let c : _ → Pend := fun i => ⟨aeval (singularCohomologyB.map ℚ ℚ 2 gc : Module.End ℚ _) a (cls i),
    (ha _ (map_pow_eq_one hgcN 2) _).1⟩
  set Im := (P2.map (singularCohomologyB.map ℚ ℚ 2 j)).comap Pend.subtype
  let Ψ : ↥(P3c ⊓ LinearMap.ker F) →ₗ[ℚ] ↥Pend ⧸ Im :=
    Im.mkQ ∘ₗ bz.constr ℚ c
  have hjP : ∀ y ∈ P2, singularCohomologyB.map ℚ ℚ 2 j y ∈ Pend := fun y hy =>
    apply_mem_primitivePart _ (map_map_comm
      (fun z => (Subtype.ext ((hgc z).trans (hgUval (j z)).symm) : j (gc z) = gU' (j z))) 2) hy
  have hΨ : Function.Injective Ψ := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨y, hy, hyz⟩ : ∃ y ∈ P2, singularCohomologyB.map ℚ ℚ 2 j y =
        (bz.constr ℚ c z : singularCohomologyB ℚ ↥(U ∩ W) ℚ 2) :=
      (Submodule.Quotient.mk_eq_zero Im).1 hz
    obtain ⟨⟨ψ, hψ⟩, rfl⟩ := singularCohomologyB.exists_mk_eq y
    let t := fun i => bz.repr z i
    have hzsum : (∑ i, t i • bz i) = z := bz.sum_repr z
    let φs := ∑ i, t i • φ i
    let αs := (∑ i, t i • α i) - ψ
    have hφs : φs ∈ compactSupportCocycles (univ : Set ↥U) 3 :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hφ i)
    have hαs : singularCoboundary ℚ ↥U ℚ 2 αs = φs := by
      simp only [αs, φs, map_sub, map_sum, map_smul, hα, mem_singularCocycles_iff.1 hψ, sub_zero]
    have hφsK : singularCochainMap ℚ ℚ 3 j φs = 0 := by
      simp only [φs, map_sum, map_smul, hjφ, smul_zero, Finset.sum_const_zero]
    have hc : singularCochainMap ℚ ℚ 2 j αs ∈ singularCocyclesB ℚ ↥(U ∩ W) ℚ 2 := by
      rw [mem_singularCocycles_iff, ← singularCochainMap_singularCoboundary, hαs, hφsK]
    have hzero : aeval (singularCohomologyB.map ℚ ℚ 2 gc : Module.End ℚ _) a
        (Submodule.Quotient.mk ⟨_, hc⟩ : singularCohomologyB ℚ ↥(U ∩ W) ℚ 2) = 0 := by
      have e : (Submodule.Quotient.mk ⟨_, hc⟩ : singularCohomologyB ℚ ↥(U ∩ W) ℚ 2) =
          (∑ i, t i • cls i) -
            singularCohomologyB.map ℚ ℚ 2 j (Submodule.Quotient.mk ⟨ψ, hψ⟩) := by
        rw [singularCohomologyB.map_mk]
        let Q := ((singularCoboundariesB ℚ ↥(U ∩ W) ℚ 2).submoduleOf
          (singularCocyclesB ℚ ↥(U ∩ W) ℚ 2)).mkQ
        show Q ⟨_, hc⟩ = (∑ i, t i • Q ⟨_, hcy i⟩) - Q (singularCocycleMap ℚ ℚ 2 j ⟨ψ, hψ⟩)
        simp only [← map_smul, ← map_sum, ← map_sub]
        refine congrArg Q (Subtype.ext ?_)
        simp [αs, coe_singularCocycleMap]
      rw [e, map_sub, (ha _ (map_pow_eq_one hgcN 2) _).2 (hjP _ hy), hyz, map_sum]
      simp only [Basis.constr_apply_fintype, Basis.equivFun_apply, Submodule.coe_sum,
        Submodule.coe_smul, map_smul, c, t, sub_self]
    obtain ⟨hc', hc''⟩ := exists_aeval_mk_eq gc a hc
    obtain ⟨μ, hμ⟩ := mem_singularCoboundaries_succ_iff.1
      (singularCohomologyB.mk_eq_zero_iff.1 (hc''.symm.trans hzero))
    let μ' : singularCochain ↥U ℚ 1 :=
      singularCochainMap ℚ ℚ 1 (subsetInclusion U) (extendByZero (U ∩ W) μ)
    let η' := aeval (singularCochainMap ℚ ℚ 2 (gU' : C(↥U, ↥U)) : Module.End ℚ _) a αs -
      singularCoboundary ℚ ↥U ℚ 1 μ'
    have hη' : singularCochainMap ℚ ℚ 2 j η' = 0 := by
      rw [map_sub, apply_aeval_of_comm (T' := singularCochainMap ℚ ℚ 2 gc) _ (fun x => by
          rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCochainMap_comp,
            ← singularCochainMap_comp, hjg]),
        singularCochainMap_singularCoboundary, singularCochainMap_inclusionMap_subsetInclusion,
        singularCochainMap_subsetInclusion_extendByZero, hμ, sub_self]
    have hzmk : z.1 = Subquotient.mk hφs := by
      conv_lhs => rw [← hzsum]
      simp only [Submodule.coe_sum, Submodule.coe_smul, ← hφz]
      simp only [φs, Subquotient.mk, ← Submodule.mkQ_apply]
      simp only [← map_smul, ← map_sum]
      exact congrArg _ (Subtype.ext (by simp))
    refine Subtype.ext (hzmk.trans ?_)
    have hfix : aeval (compactSupportCohomologyMap 3 gU') a (Subquotient.mk hφs) =
        Subquotient.mk hφs := (ha _ hTc _).2 (hzmk ▸ z.2.1)
    rw [← hfix]
    refine (Subquotient.aeval_map_mk _ _ _ a hφs).trans ((Subquotient.mk_eq_zero_iff _).2
      (mem_compactSupportCoboundaries_succ.2
        ⟨η', ⟨Subtype.val ⁻¹' Wᶜ, ?_, subset_univ _, fun σ hσ => ?_⟩, ?_⟩))
    · rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_right.2 (compl_subset_comm.1 hUW)]
      exact hW.isClosed_compl.isCompact
    · have hσW : ∀ t, SingularSimplex.toMap
          (singularSimplexMap 2 (subsetInclusion U) σ) t ∈ U ∩ W :=
        fun t => ⟨(SingularSimplex.toMap σ t).2, not_not.1 (hσ t)⟩
      refine Eq.trans ?_ (congrFun hη' (restrictSimplex _ hσW))
      exact congrArg η' (SingularSimplex.ext_toMap fun t => Subtype.ext
        (toMap_restrictSimplex _ hσW t).symm)
    · rw [map_sub, singularCoboundary_sq_apply, sub_zero]
      refine (apply_aeval_of_comm (T := singularCochainMap ℚ ℚ 2 (gU' : C(↥U, ↥U)))
        (T' := singularCochainMap ℚ ℚ 3 (gU' : C(↥U, ↥U))) (singularCoboundary ℚ ↥U ℚ 2)
        (fun x => (singularCochainMap_singularCoboundary ℚ ℚ 2 _ x).symm) a αs).trans ?_
      rw [hαs]
  have hker := LinearMap.finrank_le_finrank_of_injective hΨ
  have himg : finrank ℚ Im = finrank ℚ (P2.map (singularCohomologyB.map ℚ ℚ 2 j)) :=
    (Submodule.comapSubtypeEquivOfLe (Submodule.map_le_iff_le_comap.2 hjP)).finrank_eq
  have hquot := Submodule.finrank_quotient_add_finrank Im
  have hsum := finrank_map_add_finrank_inf_ker F P3c
  have h2' : finrank ℚ P2 ≤ finrank ℚ A' +
      finrank ℚ (P2.map (singularCohomologyB.map ℚ ℚ 2 j)) := h2
  have hη' : finrank ℚ Pend ≤ η := hη
  omega

end CassonGordon

end
