/-
Finiteness of the cohomology of cyclic coverings of a complement which deforms into a compact set.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.FiniteGenerationCover
import Canon.Lemmas.CassonGordon.CyclicCoverBound.ModFiniteness
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.SingularCohomology.CompactRetractFinite
import Canon.Lemmas.SingularHomology.IntToRat
import Canon.Lemmas.SingularHomology.Basic

/-!
# Complements which deform into a compact set

Let `Z` be a closed subset with flat charts of a manifold `M`, which need not be compact, and let
a homotopy of the identity of `Zᶜ` move it over a compact set of `M`, as for a plane of `ℝ⁴` that
is a cone outside a ball.  Lifting the homotopy shows that the homology of an infinite cyclic
covering of a finite covering of `Zᶜ` comes from the part over a neighbourhood of the compact set,
so it is shift finitely generated.  If `Zᶜ` is a homology circle, a covering of prime power degree
of its infinite cyclic covering then has finite dimensional rational cohomology.

## Main results

* `CassonGordon.isShiftFG_top_of_deformation`.
* `CassonGordon.finiteDimensional_cohomology_of_cyclic_covering`.
-/

open CategoryTheory AlgebraicTopology CyclicCovering SingularHomology Set Topology unitInterval

namespace CassonGordon

variable {E Y' M : Type} [TopologicalSpace E] [TopologicalSpace Y'] [TopologicalSpace M]
  [AddAction ℤ E] {Z : Set M} [LocallyPathConnectedSpace ↥Zᶜ] {r : Y' → ↥Zᶜ} {p : E → Y'}

/-- **Finite generation, for a complement which deforms into a compact set.** -/
theorem isShiftFG_top_of_deformation [T2Space M] {n m : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (hZ : IsClosed Z)
    (hflat : ∀ x ∈ Z, TopManifold.HasFlatChartAt n m Z x) {L : Set M} (hL : IsCompact L)
    (D : C(I × ↥Zᶜ, ↥Zᶜ)) (hD0 : ∀ y, D (0, y) = y) (hD1 : ∀ y, (D (1, y) : M) ∈ L)
    (hp : IsAddQuotientCoveringMap p ℤ) (hr : IsCoveringMap r)
    (hfin : ∀ y, (r ⁻¹' {y}).Finite) (k : ℕ) :
    (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))).IsShiftFG
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y,
            hp.continuous_const_vadd 1⟩)).hom.toAddMonoidHom := by
  classical
  have hj : Continuous fun y => ((r y : ↥Zᶜ) : M) := continuous_subtype_val.comp hr.continuous
  have hnear : IsShiftFiniteNear hp (fun y => ((r y : ↥Zᶜ) : M)) L := by
    refine isShiftFiniteNear_of_forall_exists_isOpen hp hj hL fun x _ => ?_
    obtain ⟨Φ, 𝒪, hx, h𝒪, hΦ⟩ : ∃ (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
        (𝒪 : Finset (Set (EuclideanSpace ℝ (Fin n)))), x ∈ Φ.source ∧
        (∀ O ∈ 𝒪, IsOpen O ∧ Convex ℝ O) ∧
        Φ '' (Φ.source ∩ Z) = Φ.target \ id ⁻¹' ⋃₀ (𝒪 : Set (Set _)) := by
      by_cases hx : x ∈ Z
      · obtain ⟨Φ, hxΦ, hΦ⟩ := hflat x hx
        obtain ⟨𝒪, h𝒪, e⟩ := exists_finset_compl_coordPlane n m
        exact ⟨Φ, 𝒪, hxΦ, h𝒪, by rw [hΦ, preimage_id, ← e, Set.sdiff_compl]⟩
      · refine ⟨(chartAt (EuclideanSpace ℝ (Fin n)) x).restrOpen Zᶜ hZ.isOpen_compl, {univ},
          ?_, ?_, ?_⟩
        · rw [OpenPartialHomeomorph.restrOpen_source]
          exact ⟨mem_chart_source _ x, hx⟩
        · intro O hO
          rw [Finset.mem_singleton.1 hO]
          exact ⟨isOpen_univ, convex_univ⟩
        · rw [Finset.coe_singleton, Set.sUnion_singleton, preimage_univ, Set.sdiff_univ,
            OpenPartialHomeomorph.restrOpen_source, Set.image_eq_empty]
          ext y
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
          tauto
    exact ⟨Φ.source, Φ.open_source, hx, fun L' hL' _ hL'c =>
      isShiftFiniteNear_of_chart hp hr hfin Φ IsEmbedding.id (by rw [range_id]; exact convex_univ)
        𝒪 h𝒪 hΦ hL'c hL'⟩
  obtain ⟨N', -, hLN, hsub, hfg⟩ := hnear univ isOpen_univ (subset_univ L)
  refine isShiftFG_top_of_isShiftFinite_univ hp (fun k => ?_) k
  refine (hfg k).mono fun x _ => ?_
  -- lift the deformation through `r` and `p`
  let G₁ : C(I × Y', Y') := hr.liftHomotopy
    (D.comp ⟨fun a => (a.1, r a.2),
      continuous_fst.prodMk (hr.continuous.comp continuous_snd)⟩) (ContinuousMap.id Y')
    fun y => hD0 (r y)
  have hG₁0 : ∀ y, G₁ (0, y) = y := fun y => hr.liftPath_zero ..
  have hG₁ : ∀ t y, r (G₁ (t, y)) = D (t, r y) := fun t y =>
    congr_fun (hr.liftPath_lifts ..) t
  let G : C(I × E, E) := hp.isCoveringMap.liftHomotopy
    (G₁.comp ⟨fun a => (a.1, p a.2),
      continuous_fst.prodMk (hp.isCoveringMap.continuous.comp continuous_snd)⟩)
    (ContinuousMap.id E) fun e => hG₁0 (p e)
  have hG0 : ∀ e, G (0, e) = e := fun e => hp.isCoveringMap.liftPath_zero ..
  have hG : ∀ t e, p (G (t, e)) = G₁ (t, p e) := fun t e =>
    congr_fun (hp.isCoveringMap.liftPath_lifts ..) t
  have hmem : ∀ e : E, G (1, e) ∈ p ⁻¹' ((fun y => ((r y : ↥Zᶜ) : M)) ⁻¹' N') := fun e => by
    show ((r (p (G (1, e))) : ↥Zᶜ) : M) ∈ N'
    rw [hG, hG₁]
    exact hLN (hD1 _)
  let u : C(↥(p ⁻¹' ((fun y => ((r y : ↥Zᶜ) : M)) ⁻¹' univ)),
      ↥(p ⁻¹' ((fun y => ((r y : ↥Zᶜ) : M)) ⁻¹' N'))) :=
    ⟨fun e => ⟨G (1, e.1), hmem e.1⟩,
      (G.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk
        fun e => hmem e.1⟩
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)
  have hid : F.map (TopCat.ofHom u ≫ subspaceInclusion
      (Set.preimage_mono (f := p) (Set.preimage_mono (f := fun y => ((r y : ↥Zᶜ) : M)) hsub))) =
        𝟙 _ := by
    rw [← CategoryTheory.Functor.map_id]
    refine singularHomologyFunctor_map_eq_of_homotopic _ k (ContinuousMap.Homotopic.symm ?_)
    exact ⟨{ toContinuousMap := ⟨fun a => ⟨G (a.1, a.2.1), mem_univ _⟩,
                (G.continuous.comp (continuous_fst.prodMk
                  (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
             map_zero_left := fun e => Subtype.ext (hG0 e.1)
             map_one_left := fun e => rfl }⟩
  refine ⟨(F.map (TopCat.ofHom u)).hom x, ?_⟩
  have h1 := congrArg (fun f => f.hom x) hid
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] at h1
  exact h1

variable {E₀ : Type} [TopologicalSpace E₀] [AddAction ℤ E₀] {q : E₀ → ↥Zᶜ} {π : C(E, E₀)}
  {P : ℕ} [Fact P.Prime] {a : ℕ}

/-- **Finite dimension.**  A covering of prime power degree of the infinite cyclic covering of a
homology circle `Zᶜ`, itself an infinite cyclic covering of a finite covering of `Zᶜ`, has finite
dimensional rational cohomology. -/
theorem finiteDimensional_cohomology_of_cyclic_covering [T2Space M] {n m : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (hZ : IsClosed Z)
    (hflat : ∀ x ∈ Z, TopManifold.HasFlatChartAt n m Z x) {L : Set M} (hL : IsCompact L)
    (D : C(I × ↥Zᶜ, ↥Zᶜ)) (hD0 : ∀ y, D (0, y) = y) (hD1 : ∀ y, (D (1, y) : M) ∈ L)
    (hq : IsAddQuotientCoveringMap q ℤ) [PathConnectedSpace E₀]
    (h₁ : Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥Zᶜ)) ≃+ ℤ))
    (h₂ : ∀ k, 2 ≤ k → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥Zᶜ)))
    (hp : IsAddQuotientCoveringMap p ℤ) (hr : IsCoveringMap r)
    (hfin : ∀ y, (r ⁻¹' {y}).Finite)
    (hπ : IsCoveringMap π) (hsurj : Function.Surjective π) {G : E ≃ₜ E}
    (hπG : ∀ x, π (G x) = π x) (hfib : ∀ x y, π x = π y → ∃ i : ℕ, y = (G ^ i) x)
    (hG : G ^ P ^ a = 1) (hfree : ∀ x i, 0 < i → i < P ^ a → (G ^ i) x ≠ x) (k : ℕ) :
    FiniteDimensional ℚ (singularCohomologyB ℚ E ℚ (k + 1)) := by
  have hf := finite_homology_rat_of_cyclic_covering G hq h₁ h₂
    (isShiftFG_top_of_deformation hZ hflat hL D hD0 hD1 hq (r := id) (Homeomorph.refl _).isCoveringMap
      fun y => by simp)
    hπ hsurj hπG hfib hG hfree hp k
    (isShiftFG_top_of_deformation hZ hflat hL D hD0 hD1 hp hr hfin (k + 1))
  have : Module.Finite ℚ ((singularChainComplexB ℚ E).homology (k + 1)) :=
    Module.Finite.equiv (singularHomologyEquivB E (k + 1) ℚ)
  obtain ⟨e⟩ := nonempty_singularCohomologyB_rat_equiv_dual E (k + 1)
  exact Module.Finite.equiv e.symm

end CassonGordon
