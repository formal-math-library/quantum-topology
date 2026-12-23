/-
Bare maps near a map with the same domain are near it everywhere.
-/
import Canon.Lemmas.BareCurves.Regluing.Maps

/-!
# Values of near maps

If a bare map is near `u` off finitely many points, the values near such a point could be near the
value of `u` at another one. This does not happen if the domains are homeomorphic: then small discs
about the points are connected, and near their frontiers the values are known. The domains of nearly
holomorphic maps are homeomorphic if no Euler characteristic is lost.

## Main results

* `BareCurves.eventually_forall_mem_of_isHomeomorph`: the values of near maps.
* `BareCurves.eventually_exists_isHomeomorph`: nearly holomorphic maps.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Bare maps near `u` whose domains are homeomorphic to that of `u` are near `u` everywhere. -/
theorem eventually_forall_mem_of_isHomeomorph {X : Type} [TopologicalSpace X] [T2Space X]
    {L : Set X} (u : BareMap L) (P : Finset u.carrier) {U : Set (u.carrier × X)} (hU : IsOpen U)
    (hU' : ∀ p, (p, u.toFun p) ∈ U) :
    ∀ᶠ q in u.exactApproach P, IsHomeomorph q.2 → ∀ p, (p, q.1.toFun (q.2 p)) ∈ U := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have hu := u.continuous_toFun
  -- disjoint neighbourhoods of the values at `P`
  obtain ⟨D, hD, hD'⟩ := P.finite_toSet.t2_separation
  obtain ⟨G, hG, hG'⟩ := (P.finite_toSet.image u.toFun).t2_separation
  choose A Y hA hY hpA hpY hAY using fun p => isOpen_prod_iff.1 hU p _ (hU' p)
  let E (y : X) : Set X := G y ∩ ⋂ b ∈ P, {x | u.toFun b = y → x ∈ Y b}
  have hE (y : X) : IsOpen (E y) := by
    refine (hG y).2.inter (P.finite_toSet.isOpen_biInter fun b _ => ?_)
    by_cases hb : u.toFun b = y
    · simpa [hb] using hY b
    · simp [hb]
  have hE' (a) : u.toFun a ∈ E (u.toFun a) :=
    ⟨(hG _).1, mem_iInter₂.2 fun b _ hb => hb ▸ hpY b⟩
  -- small discs
  choose q hq hqu using u.isBare
  have h₁ (a : u.carrier) : D a ∩ A a ∩ u.toFun ⁻¹' E (u.toFun a) ∩ {q a}ᶜ ∈ 𝓝 a :=
    ((((hD a).2.inter (hA a)).inter ((hE _).preimage hu)).inter isOpen_compl_singleton).mem_nhds
      ⟨⟨⟨(hD a).1, hpA a⟩, hE' a⟩, fun h => hqu a (congrArg u.toFun h).symm⟩
  choose C hC hC' hCs using fun a => exists_mem_nhds_isClosed_subset (h₁ a)
  let W (a : u.carrier) := connectedComponentIn (interior (C a)) a
  have hWC (a) : W a ⊆ C a := (connectedComponentIn_subset _ _).trans interior_subset
  have haW (a) : a ∈ W a := mem_connectedComponentIn (mem_interior_iff_mem_nhds.2 (hC a))
  have hWo (a) : IsOpen (W a) := isOpen_interior.connectedComponentIn
  let U' : Set (u.carrier × X) := U ∩ ⋂ a ∈ P, {x | x.1 ∈ C a → x.2 ∈ E (u.toFun a)}
  have h₂ : IsOpen U' := by
    refine hU.inter (P.finite_toSet.isOpen_biInter fun a _ => ?_)
    simp only [imp_iff_not_or]
    exact ((hC' a).isOpen_compl.preimage continuous_fst).union ((hE _).preimage continuous_snd)
  have h₃ (p) : (p, u.toFun p) ∈ U' := ⟨hU' p, mem_iInter₂.2 fun a _ ha => (hCs a ha).1.2⟩
  filter_upwards [eventually_isCloseOff (u := fun q => q.1) (ψ := fun q => q.2) tendsto_id
    (isOpen_biUnion fun a _ => hWo a) (fun a ha => mem_biUnion ha (haW a)) h₂ h₃]
    with v ⟨_, hv, hv'⟩ hθ p
  by_cases hp : p ∈ ⋃ a ∈ P, W a
  swap
  · exact (hv p hp).1
  obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 hp
  let f (p : u.carrier) := v.1.toFun (v.2 p)
  have hf : Continuous f := v.1.continuous_toFun.comp hθ.continuous
  -- the frontier of the disc
  obtain ⟨p₁, hp₁, hp₁'⟩ : ∃ p₁ ∈ closure (W a), p₁ ∉ W a := by
    by_contra! h
    have h₄ : IsClopen (W a) := ⟨isClosed_of_closure_subset h, hWo a⟩
    exact (hCs a (hWC a (h₄.connectedComponent_subset (haW a) (hq a)))).2 rfl
  have hp₁C : p₁ ∈ C a := closure_minimal (hWC a) (hC' a) hp₁
  have h₄ : p₁ ∉ ⋃ b ∈ P, W b := fun h => by
    obtain ⟨b, hb, hpb⟩ := mem_iUnion₂.1 h
    have hab : a ≠ b := fun hab => hp₁' (hab ▸ hpb)
    exact disjoint_left.1 (hD' ha hb hab) (hCs a hp₁C).1.1.1 (hCs b (hWC b hpb)).1.1.1
  obtain ⟨p₂, hp₂, hp₂'⟩ := mem_closure_iff.1 hp₁ (f ⁻¹' E (u.toFun a)) ((hE _).preimage hf)
    (mem_iInter₂.1 (hv p₁ h₄).2 a ha hp₁C)
  -- the values on the disc
  have h₅ : W a ⊆ f ⁻¹' E (u.toFun a) := by
    refine IsPreconnected.subset_left_of_subset_union ((hE _).preimage hf)
      (v := f ⁻¹' ⋃ b ∈ {b ∈ P | u.toFun b ≠ u.toFun a}, E (u.toFun b))
      ((isOpen_biUnion fun b _ => hE (u.toFun b)).preimage hf) (Disjoint.preimage _
        (disjoint_iUnion₂_right.2 fun b hb => ?_)) (fun p hp => ?_) ⟨p₂, hp₂', hp₂⟩
          isPreconnected_connectedComponentIn
    · obtain ⟨hb, hba⟩ := Finset.mem_filter.1 hb
      exact (hG' (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) hba.symm).mono inter_subset_left
        inter_subset_left
    · obtain ⟨p', hp', hpp'⟩ := hv' (v.2 p) fun ⟨p', hp', h⟩ =>
        hp' (hθ.injective h ▸ mem_biUnion ha hp)
      obtain ⟨b, hb, hpb⟩ := mem_iUnion₂.1 hp'
      have h₅ : f p ∈ E (u.toFun b) := mem_iInter₂.1 hpp'.2 b hb (hWC b hpb)
      by_cases hba : u.toFun b = u.toFun a
      · exact .inl (hba ▸ h₅)
      · exact .inr (mem_biUnion (Finset.mem_filter.2 ⟨hb, hba⟩) h₅)
  exact hAY a ⟨(hCs a (hWC a hpa)).1.1.2, mem_iInter₂.1 (h₅ hpa).2 a ha rfl⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}

/-- **Nearly holomorphic maps near** `u` with at least the Euler characteristic of `u` have the same
domain, up to a homeomorphism for which they are near `u` everywhere. -/
theorem eventually_exists_isHomeomorph (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (u : BareMap (range i)) (P : Finset u.carrier) {O : Set u.carrier} (hO : IsOpen O)
    (hP : ↑P ⊆ O) {U : Set (u.carrier × X)} (hU : IsOpen U) (hU' : ∀ p, (p, u.toFun p) ∈ U) :
    ∀ᶠ q in nearly σ J u P, eulerCharacteristic u.carrier ≤ eulerCharacteristic q.1.carrier →
      ∃ θ : u.carrier → q.1.carrier, IsHomeomorph θ ∧ (∀ p ∉ O, θ p = q.2 p) ∧
        ∀ p, (p, q.1.toFun (θ p)) ∈ U := by
  have : T2Space X := hw.isEmbedding.t2Space
  filter_upwards [eventually_nearly_exists_diffeomorph hw hJ hσ hi hc u P hO hP
    (eventually_forall_mem_of_isHomeomorph u P hU hU')] with q hq h
  obtain ⟨θ, hθ, hB⟩ := hq h
  have h₁ : IsHomeomorph θ := θ.toHomeomorph.isHomeomorph
  exact ⟨θ, h₁, fun _ hp => hθ hp, hB h₁⟩

end BareCurves
