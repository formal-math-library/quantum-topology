/-
Boundary circles under maps of surfaces that are onto on fundamental groups.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Topology.CircleMaps

/-!
# Boundary circles under degree one maps of surfaces

The classes of maps to the circle that are null on the boundary circles of a surface of genus `g`
form a group of rank `2 g`. A map of surfaces carrying boundary to boundary and onto on
fundamental groups pulls these classes back injectively, so it does not lower the genus. If
moreover the first homology groups have one rank and the boundary goes onto the boundary, the two
surfaces have as many boundary circles, and one circle lies over each.

## Main results

* `Surface.IsOfType.exists_boundary_circles_finrank_kernel`
* `Surface.subset_range_of_isPreconnected`
* `Surface.exists_range_eq_of_injective`
* `Surface.IsOfType.genus_le_of_surjective`
* `Surface.IsOfType.eq_and_forall_exists_circle_of_surjective`
-/

noncomputable section

open Set Function Topology Bruschlinsky

namespace Surface

/-- **The classes null on the boundary circles have rank `2 g`**, for some parametrisation of the
boundary circles. -/
theorem IsOfType.exists_boundary_circles_finrank_kernel {S : Type*} [TopologicalSpace S] {g n : ℕ}
    (hS : IsOfType S g n 0) :
    ∃ c : Fin n → C(Circle, S), (∀ i j z w, c i z = c j w → i = j ∧ z = w) ∧
      (∀ x, ¬ IsPlanarAt x ↔ ∃ i z, c i z = x) ∧ Module.Finite ℤ (kernel c) ∧
      Module.finrank ℤ (kernel c) = 2 * g := by
  classical
  obtain ⟨N, W, ⟨e⟩⟩ := hS.exists_bordism
  have := hS.connectedSpace
  have : ConnectedSpace W.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨x⟩ : Nonempty W.carrier := inferInstance
  set v : ConnectedComponents W.carrier := ConnectedComponents.mk x
  have hW := BordismB.isOfType_carrier_of_connectedSpace W v
  have hg : g = BordismB.genus W v := hS.genus_unique (hW.of_homeomorph e)
  have hfib : (ConnectedComponents.mk ⁻¹' {v} : Set W.carrier) = univ :=
    eq_univ_of_forall fun y => Subsingleton.elim _ _
  have hS' : IsOfType ↥(ConnectedComponents.mk ⁻¹' {v} : Set W.carrier) g n 0 :=
    hS.of_homeomorph
      (((Homeomorph.setCongr hfib).trans (Homeomorph.Set.univ W.carrier)).trans e).symm
  have hn : n = BordismB.endCount W v := BordismB.endCount_eq_of_isOfType W v hS'
  rw [BordismB.endCount_of_connectedSpace, ← Fintype.card_sum] at hn
  let ε := (Fintype.equivFinOfCardEq hn.symm).symm
  refine ⟨fun i => (e : C(W.carrier, S)).comp (BordismB.endCircles W (ε i)), fun i j z w h => ?_,
    fun y => ?_, ?_⟩
  · have h' := BordismB.injective_endCircles W (a₁ := (ε i, z)) (a₂ := (ε j, w))
      (e.injective h)
    exact ⟨ε.injective (congrArg Prod.fst h'), congrArg Prod.snd h'⟩
  · obtain ⟨y, rfl⟩ := e.surjective y
    rw [isPlanarAt_homeomorph_iff e]
    constructor
    · intro hy
      obtain ⟨i, z, hz⟩ := BordismB.exists_endCircles_eq W hy
      exact ⟨ε.symm i, z, by simp [hz]⟩
    · rintro ⟨i, z, hz⟩
      rw [← e.injective hz]
      exact BordismB.not_isPlanarAt_endCircles W _ z
  · have hker : (kernel fun i => (e : C(W.carrier, S)).comp (BordismB.endCircles W (ε i))).map
        (pullbackEquiv e).toLinearMap = kernel (BordismB.endCircles W) := by
      ext α
      rw [Submodule.mem_map_equiv]
      simp only [mem_kernel]
      constructor
      · intro h i
        have := h (ε.symm i)
        rwa [Equiv.apply_symm_apply, ← degree_pullback, ← pullbackEquiv_apply,
          LinearEquiv.apply_symm_apply] at this
      · intro h i
        rw [← degree_pullback, ← pullbackEquiv_apply, LinearEquiv.apply_symm_apply]
        exact h _
    have hfin : Module.Finite ℤ (kernel (BordismB.endCircles W)) :=
      (BordismB.hasGenus W).isSurface.finite_kernel
    let E := ((pullbackEquiv e).submoduleMap
      (kernel fun i => (e : C(W.carrier, S)).comp (BordismB.endCircles W (ε i)))).trans
        (LinearEquiv.ofEq _ _ hker)
    refine ⟨Module.Finite.equiv E.symm, ?_⟩
    rw [E.finrank_eq, hg, BordismB.genus]
    have hmod : BordismB.genusModule W v = kernel (BordismB.endCircles W) := by
      rw [BordismB.genusModule, kernelAt, hfib, supported_univ, inf_top_eq]
    have heven := (BordismB.hasGenus W).even v
    rw [hmod] at heven ⊢
    obtain ⟨k, hk⟩ := heven
    omega

/-- A connected set in the union of disjoint circles that meets one of them lies on it. -/
theorem subset_range_of_isPreconnected {S : Type*} [TopologicalSpace S] [T2Space S] {n : ℕ}
    {c : Fin n → C(Circle, S)} (hc : ∀ i j z w, c i z = c j w → i = j ∧ z = w) {K : Set S}
    (hK : IsPreconnected K) (hsub : ∀ y ∈ K, ∃ i z, c i z = y) {i : Fin n} {y : S} (hy : y ∈ K)
    (hyi : y ∈ range (c i)) : K ⊆ range (c i) := by
  have hcl : ∀ j, IsClosed (range (c j)) := fun j => (isCompact_range (c j).continuous).isClosed
  set V := ⋃ j : {j // j ≠ i}, range (c j.1)
  have hUV : range (c i) ∩ V = ∅ := eq_empty_iff_forall_notMem.2 fun u hu => by
    obtain ⟨⟨z, rfl⟩, hv⟩ := hu
    obtain ⟨j, w, hw⟩ := mem_iUnion.1 hv
    exact j.2 (hc _ _ _ _ hw).1
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hK _ V (hcl i)
    (isClosed_iUnion_of_finite fun j => hcl j.1) (fun u hu => ?_)
    (by rw [hUV, inter_empty])).resolve_right fun hV => ?_
  · obtain ⟨j, z, hz⟩ := hsub u hu
    by_cases h : j = i
    · exact Or.inl ⟨z, h ▸ hz⟩
    · exact Or.inr (mem_iUnion.2 ⟨⟨j, h⟩, z, hz⟩)
  · exact eq_empty_iff_forall_notMem.1 hUV y ⟨hyi, hV hy⟩

/-- An injective closed curve in the union of disjoint circles is one of them. -/
theorem exists_range_eq_of_injective {S : Type*} [TopologicalSpace S] [T2Space S] {n : ℕ}
    {c : Fin n → C(Circle, S)} (hc : ∀ i j z w, c i z = c j w → i = j ∧ z = w) {γ : C(Circle, S)}
    (hγ : Injective γ) (hsub : ∀ z, ∃ i w, c i w = γ z) : ∃ i, range γ = range (c i) := by
  obtain ⟨i, w, hw⟩ := hsub 1
  have hone : range γ ⊆ range (c i) := subset_range_of_isPreconnected hc
    (isPreconnected_range γ.continuous) (fun y ⟨v, hv⟩ => hv ▸ hsub v) ⟨1, rfl⟩ ⟨w, hw⟩
  refine ⟨i, hone.antisymm ?_⟩
  rintro _ ⟨u, rfl⟩
  have hemb : IsEmbedding (c i) := ((c i).continuous.isClosedEmbedding fun z w h =>
    (hc i i z w h).2).isEmbedding
  let ψ : C(Circle, Circle) := ⟨fun z => hemb.toHomeomorph.symm ⟨_, hone ⟨z, rfl⟩⟩, by fun_prop⟩
  have hψ : ∀ z, c i (ψ z) = γ z := fun z =>
    congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply ⟨_, hone ⟨z, rfl⟩⟩)
  obtain ⟨v, hv⟩ := Circle.surjective_of_continuous_of_injective ψ.continuous
    (fun z z' h => hγ (by rw [← hψ, ← hψ, h])) u
  exact ⟨v, (hψ v).symm.trans (congrArg _ hv)⟩

variable {A S : Type*} [TopologicalSpace A] [TopologicalSpace S] {g₁ n₁ g n : ℕ}
  (hA : IsOfType A g₁ n₁ 0) (hS : IsOfType S g n 0) (φ : C(A, S))
  (hbd : ∀ a, ¬ IsPlanarAt a → ¬ IsPlanarAt (φ a)) {a₀ : A}
  (hsur : Surjective (FundamentalGroup.map φ a₀))

include hA hS hbd hsur in
/-- **A map carrying boundary to boundary and onto on fundamental groups does not lower the
genus.** -/
theorem IsOfType.genus_le_of_surjective : g ≤ g₁ := by
  obtain ⟨cA, -, hAb, hAf, hAr⟩ := hA.exists_boundary_circles_finrank_kernel
  obtain ⟨cS, hSi, hSb, hSf, hSr⟩ := hS.exists_boundary_circles_finrank_kernel
  have := hS.connectedSpace
  have := hS.t2Space
  have := hS.pathConnectedSpace
  have := hS.locallyPathConnectedSpace
  have hinj : Injective (pullback φ) := by
    rw [injective_iff_map_eq_zero]
    intro α hα
    obtain ⟨u, rfl⟩ := cls_surjective α
    rw [pullback_cls, cls_eq_zero_iff] at hα
    refine cls_eq_zero_iff.2 (isNull_of_loopDegree_eq_one (φ a₀) (MonoidHom.ext fun γ => ?_))
    obtain ⟨δ, rfl⟩ := hsur γ
    have := DFunLike.congr_fun (loopDegree_eq_one_of_isNull a₀ hα) δ
    rw [loopDegree_apply] at this ⊢
    refine Eq.trans ?_ this
    congr 1
    induction δ using Path.Homotopic.Quotient.ind with | mk δ => rfl
  have hmap : (kernel cS).map (pullback φ) ≤ kernel cA := by
    rintro _ ⟨α, hα, rfl⟩
    rw [mem_kernel]
    intro j
    rw [degree_pullback]
    -- the image of a circle lies on one circle
    obtain ⟨i, hi⟩ : ∃ i, range (φ.comp (cA j)) ⊆ range (cS i) := by
      obtain ⟨i, z, hz⟩ := (hSb _).1 (hbd _ ((hAb _).2 ⟨j, 1, rfl⟩))
      exact ⟨i, subset_range_of_isPreconnected hSi (isPreconnected_range (φ.comp (cA j)).continuous)
        (fun y ⟨w, hw⟩ => (hSb y).1 (hw ▸ hbd _ ((hAb _).2 ⟨j, w, rfl⟩))) ⟨1, rfl⟩ ⟨z, hz⟩⟩
    have hemb : IsEmbedding (cS i) := ((cS i).continuous.isClosedEmbedding fun z w h =>
      (hSi i i z w h).2).isEmbedding
    let ψ : C(Circle, Circle) := ⟨fun z => hemb.toHomeomorph.symm ⟨_, hi ⟨z, rfl⟩⟩, by fun_prop⟩
    have hψ : φ.comp (cA j) = (cS i).comp ψ := ContinuousMap.ext fun z =>
      (congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply ⟨_, hi ⟨z, rfl⟩⟩)).symm
    have h0 := (mem_kernel.1 hα) i
    obtain ⟨u, rfl⟩ := cls_surjective α
    rw [degree_cls] at h0 ⊢
    rw [hψ]
    exact isNull_iff_degree_eq_zero.1 ((isNull_iff_degree_eq_zero.2 h0).comp ψ)
  have h1 := (Submodule.equivMapOfInjective (pullback φ) hinj (kernel cS)).finrank_eq
  have h2 := Submodule.finrank_mono hmap
  omega

include hA hS hbd hsur in
/-- **One circle over each.** A map onto on fundamental groups between bordered surfaces with
first homology of one rank, under which the boundary goes onto the boundary, keeps the number of
boundary circles, and the boundary over each circle is connected. -/
theorem IsOfType.eq_and_forall_exists_circle_of_surjective (heq : 2 * g₁ + n₁ = 2 * g + n)
    (honto : ∀ y, ¬ IsPlanarAt y → ∃ a, ¬ IsPlanarAt a ∧ φ a = y) :
    n₁ = n ∧ ∀ γ : C(Circle, S), Injective γ → (∀ z, ¬ IsPlanarAt (γ z)) →
      ∃ δ : C(Circle, A), Injective δ ∧ (∀ z, ¬ IsPlanarAt (δ z)) ∧
        ∀ a, ¬ IsPlanarAt a → (φ a ∈ range γ ↔ a ∈ range δ) := by
  classical
  have := hS.t2Space
  have hle := hA.genus_le_of_surjective hS φ hbd hsur
  obtain ⟨cA, hAi, hAb, -, -⟩ := hA.exists_boundary_circles_finrank_kernel
  obtain ⟨cS, hSi, hSb, -, -⟩ := hS.exists_boundary_circles_finrank_kernel
  -- connected sets in the boundary lie on one circle
  have hone : ∀ (c : C(Circle, S)), (∀ z, ¬ IsPlanarAt (c z)) → ∀ {i z w}, cS i w = c z →
      range c ⊆ range (cS i) := fun c hc {i z w} hzw =>
    subset_range_of_isPreconnected hSi (isPreconnected_range c.continuous)
      (fun y ⟨v, hv⟩ => (hSb y).1 (hv ▸ hc v)) ⟨z, rfl⟩ ⟨w, hzw⟩
  have hJ : ∀ j, ∃ i, range (φ.comp (cA j)) ⊆ range (cS i) := fun j => by
    obtain ⟨i, w, hw⟩ := (hSb _).1 (hbd _ ((hAb _).2 ⟨j, 1, rfl⟩))
    exact ⟨i, hone _ (fun z => hbd _ ((hAb _).2 ⟨j, z, rfl⟩)) (z := 1) hw⟩
  choose J hJ using hJ
  have hsurJ : Surjective J := fun i => by
    obtain ⟨a, ha, hai⟩ := honto _ ((hSb _).2 ⟨i, 1, rfl⟩)
    obtain ⟨j, z, rfl⟩ := (hAb a).1 ha
    obtain ⟨w, hw⟩ := hJ j ⟨z, rfl⟩
    exact ⟨j, (hSi _ _ _ _ (hw.trans hai)).1⟩
  have hcard := Fintype.card_le_of_surjective J hsurJ
  simp only [Fintype.card_fin] at hcard
  obtain rfl : n₁ = n := by omega
  have hinjJ : Injective J := hsurJ.injective_of_finite (Equiv.refl _)
  refine ⟨rfl, fun γ hγi hγ => ?_⟩
  obtain ⟨i, hγr⟩ := exists_range_eq_of_injective hSi hγi fun z => (hSb _).1 (hγ z)
  obtain ⟨j, rfl⟩ := hsurJ i
  refine ⟨cA j, fun z w h => (hAi _ _ _ _ h).2, fun z => (hAb _).2 ⟨j, z, rfl⟩, fun a ha => ?_⟩
  rw [hγr]
  constructor
  · intro hmem
    obtain ⟨j', z, rfl⟩ := (hAb a).1 ha
    obtain ⟨v, hv⟩ := hmem
    obtain ⟨v', hv'⟩ := hJ j' ⟨z, rfl⟩
    exact ⟨z, by rw [hinjJ (hSi _ _ _ _ (hv'.trans hv.symm)).1]⟩
  · rintro ⟨z, rfl⟩
    exact hJ j ⟨z, rfl⟩

end Surface

end
