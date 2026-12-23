/-
The primitive cohomology of a space which consists of the translates of one open piece.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.SignatureBound

/-!
# Translates of one piece

When a map `f` of order `N` permutes freely the `N` translates of an open piece `W` making up a
space, a primitive class is determined by the restrictions to `W` of `φ(N)` of its translates.

## Main results

* `CassonGordon.eq_zero_of_forall_map_subsetInclusion_eq_zero`: classes of a disjoint union.
* `CassonGordon.subsingleton_of_openPartition`: no cohomology if no piece has any.
* `CassonGordon.finrank_primitivePart_le_of_translates`: the bound `φ(N) · dim H^k(W)`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set Module Submodule Polynomial

noncomputable section

namespace CassonGordon

/-- Beyond the degree of the cyclotomic polynomial the translates of a primitive vector carry
nothing new. -/
theorem apply_pow_eq_zero_of_mem_primitivePart {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] {N : ℕ} {T : Module.End ℚ V} (r : V →ₗ[ℚ] W) {x : V}
    (hx : x ∈ primitivePart N T) (h : ∀ i < N.totient, r ((T ^ i) x) = 0) (j : ℕ) :
    r ((T ^ j) x) = 0 := by
  have h1 : aeval T (X ^ j %ₘ cyclotomic N ℚ) x = (T ^ j) x := by
    rw [← aeval_X_pow (R := ℚ) T]
    conv_rhs => rw [← modByMonic_add_div (X ^ j : ℚ[X]) (cyclotomic N ℚ)]
    rw [map_add, LinearMap.add_apply, mul_comm, map_mul, Module.End.mul_apply,
      show aeval T (cyclotomic N ℚ) x = 0 from hx, map_zero, add_zero]
  rw [← h1, aeval_eq_sum_range, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [LinearMap.smul_apply, map_smul]
  rcases eq_or_ne ((X ^ j %ₘ cyclotomic N ℚ).coeff i) 0 with h0 | h0
  · rw [h0, zero_smul]
  · rw [h i ?_, smul_zero]
    have h2 := degree_modByMonic_lt (X ^ j : ℚ[X]) (cyclotomic.monic N ℚ)
    rw [degree_cyclotomic] at h2
    exact_mod_cast (le_degree_of_ne_zero h0).trans_lt h2

/-- A class of a disjoint union of open sets which vanishes on each of them is zero. -/
theorem eq_zero_of_forall_map_subsetInclusion_eq_zero {Z : Type} [TopologicalSpace Z] {ι : Type*}
    {S : ι → Set Z} (hS : ∀ i, IsOpen (S i)) (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hcov : ∀ z, ∃ i, z ∈ S i) {k : ℕ} {c : singularCohomologyB ℚ Z ℚ k}
    (h : ∀ i, singularCohomologyB.map ℚ ℚ k (subsetInclusion (S i)) c = 0) : c = 0 := by
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := singularCohomologyB.exists_mk_eq c
  -- a simplex lies in one of the sets
  have hmem : ∀ {m : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of Z)) _⦋m⦌),
      ∃ i, ∀ t, SingularSimplex.toMap σ t ∈ S i := fun σ => by
    obtain ⟨i, hi⟩ := hcov (SingularSimplex.toMap σ (stdSimplex.vertex 0))
    refine ⟨i, fun t => (isPreconnected_range (SingularSimplex.toMap σ).continuous).subset_left_of_subset_union
      (hS i) (isOpen_biUnion fun j (_ : j ≠ i) => hS j) ?_ ?_ ⟨_, mem_range_self _, hi⟩
      (mem_range_self t)⟩
    · exact disjoint_iUnion₂_right.2 fun j hj => hdisj (Ne.symm hj)
    · rintro z -
      obtain ⟨j, hj⟩ := hcov z
      rcases eq_or_ne j i with rfl | hji
      · exact Or.inl hj
      · exact Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩)
  cases k with
  | zero =>
    refine singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_zero_iff.2
      (funext fun σ => ?_))
    obtain ⟨i, hi⟩ := hmem σ
    have := congrFun (mem_singularCoboundaries_zero_iff.1 (singularCohomologyB.mk_eq_zero_iff.1
      (h i))) (restrictSimplex σ hi)
    change φ (singularSimplexMap 0 (subsetInclusion (S i)) (restrictSimplex σ hi)) = 0 at this
    rwa [singularSimplexMap_restrictSimplex] at this
  | succ m =>
    choose a ha using fun i =>
      mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1 (h i))
    choose J hJ using fun σ : (TopCat.toSSet.obj (TopCat.of Z)) _⦋m⦌ => hmem σ
    refine singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ_iff.2
      ⟨fun σ => a (J σ) (restrictSimplex σ (hJ σ)), funext fun τ => ?_⟩)
    obtain ⟨i, hi⟩ := hmem τ
    have hres : singularCochainMap ℚ ℚ m (subsetInclusion (S i))
        (fun σ => a (J σ) (restrictSimplex σ (hJ σ))) = a i := funext fun σ => by
      have hσ : ∀ t, SingularSimplex.toMap (singularSimplexMap m (subsetInclusion (S i)) σ) t ∈ S i :=
        fun t => (SingularSimplex.toMap σ t).2
      have hJi : J (singularSimplexMap m (subsetInclusion (S i)) σ) = i :=
        by_contra fun hne => (hdisj hne).ne_of_mem (hJ _ (stdSimplex.vertex 0))
          (hσ (stdSimplex.vertex 0)) rfl
      rw [singularCochainMap_apply]
      have hgen : ∀ l (hl : ∀ t, SingularSimplex.toMap
          (singularSimplexMap m (subsetInclusion (S i)) σ) t ∈ S l), l = i →
          a l (restrictSimplex _ hl) = a i σ := by
        rintro l hl rfl
        rw [restrictSimplex_singularSimplexMap]
      exact hgen _ _ hJi
    have := congrArg (fun χ => χ (restrictSimplex τ hi)) (ha i)
    rw [← hres, ← singularCochainMap_singularCoboundary] at this
    change _ = φ (singularSimplexMap (m + 1) (subsetInclusion (S i)) (restrictSimplex τ hi)) at this
    rw [singularCochainMap_apply] at this
    change singularCoboundary ℚ Z ℚ m _
      (singularSimplexMap (m + 1) (subsetInclusion (S i)) (restrictSimplex τ hi)) = _ at this
    rwa [singularSimplexMap_restrictSimplex] at this

/-- A space which is the disjoint union of open sets without cohomology has none. -/
theorem subsingleton_of_openPartition {Z : Type} [TopologicalSpace Z] {ι : Type*}
    {S : ι → Set Z} (hS : ∀ i, IsOpen (S i)) (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hcov : ∀ z, ∃ i, z ∈ S i) {k : ℕ} [∀ i, Subsingleton (singularCohomologyB ℚ ↥(S i) ℚ k)] :
    Subsingleton (singularCohomologyB ℚ Z ℚ k) :=
  subsingleton_of_forall_eq 0 fun _ =>
    eq_zero_of_forall_map_subsetInclusion_eq_zero hS hdisj hcov fun _ => Subsingleton.elim _ _

/-- **Translates of one piece.**  The primitive part of a space made of `N` disjoint translates
of an open piece `W` has dimension at most `φ(N)` times that of the cohomology of `W`. -/
theorem finrank_primitivePart_le_of_translates {Z : Type} [TopologicalSpace Z] {f : C(Z, Z)}
    {N : ℕ} (hf : ∀ z, (f : Z → Z)^[N] z = z) {W : Set Z} (hW : IsOpen W)
    (hdisj : ∀ i < N, ∀ j < N, i ≠ j → Disjoint ((f : Z → Z)^[i] ⁻¹' W) ((f : Z → Z)^[j] ⁻¹' W))
    (hcov : ∀ z, ∃ i < N, (f : Z → Z)^[i] z ∈ W) (k : ℕ)
    [FiniteDimensional ℚ (singularCohomologyB ℚ ↥W ℚ k)] :
    FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ k f)) ∧
      finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ k f)) ≤
        N.totient * finrank ℚ (singularCohomologyB ℚ ↥W ℚ k) := by
  let T : Module.End ℚ (singularCohomologyB ℚ Z ℚ k) := singularCohomologyB.map ℚ ℚ k f
  let r := singularCohomologyB.map ℚ ℚ k (subsetInclusion W)
  let L : primitivePart N T →ₗ[ℚ] (Fin N.totient → singularCohomologyB ℚ ↥W ℚ k) :=
    LinearMap.pi fun i => (r ∘ₗ (T ^ (i : ℕ))).domRestrict _
  have hpow : ∀ m, T ^ m =
      singularCohomologyB.map ℚ ℚ k ⟨(f : Z → Z)^[m], f.continuous.iterate m⟩ := fun m => by
    induction m with
    | zero => exact (singularCohomologyB.map_id ℚ ℚ k).symm
    | succ m ih =>
      rw [pow_succ, ih, Module.End.mul_eq_comp, ← singularCohomologyB.map_comp]
      congr 1
      exact ContinuousMap.ext fun z => (Function.iterate_succ_apply' f m z).symm
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun x hx => Subtype.ext ?_
    have hall : ∀ j, r ((T ^ j) x.1) = 0 :=
      apply_pow_eq_zero_of_mem_primitivePart r x.2 fun i hi => congrFun hx ⟨i, hi⟩
    refine eq_zero_of_forall_map_subsetInclusion_eq_zero
      (S := fun i : Fin N => (f : Z → Z)^[(i : ℕ)] ⁻¹' W)
      (fun i => hW.preimage (f.continuous.iterate _))
      (fun i j hij => hdisj i i.2 j j.2 fun h => hij (Fin.ext h))
      (fun z => (hcov z).elim fun i hi => ⟨⟨i, hi.1⟩, hi.2⟩) fun i => ?_
    -- the translate carries this piece to `W`
    have h := congrArg (singularCohomologyB.map ℚ ℚ k
      (⟨fun z => ⟨(f : Z → Z)^[(i : ℕ)] z.1, z.2⟩,
        ((f.continuous.iterate _).comp continuous_subtype_val).subtype_mk _⟩ :
        C(↥((f : Z → Z)^[(i : ℕ)] ⁻¹' W), ↥W))) (hall (N - i))
    rw [map_zero, hpow, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← singularCohomologyB.map_comp, ← singularCohomologyB.map_comp] at h
    refine (congrArg (fun F => singularCohomologyB.map ℚ ℚ k F x.1)
      (ContinuousMap.ext fun z => ?_)).trans h
    change z.1 = (f : Z → Z)^[N - i] ((f : Z → Z)^[(i : ℕ)] z.1)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel i.2.le, hf]
  refine ⟨Module.Finite.of_injective L hL, (LinearMap.finrank_le_finrank_of_injective hL).trans ?_⟩
  rw [Module.finrank_pi_fintype]
  simp

end CassonGordon
