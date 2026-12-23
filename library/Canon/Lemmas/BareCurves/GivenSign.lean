/-
Almost complex structures for which a holomorphic curve has a given sign.
-/
import Canon.Lemmas.BareCurves.BorderedCurve
import Canon.Lemmas.BareCurves.Linear.AdaptedRotation
import Canon.Lemmas.BareCurves.Linear.SignFlip
import Canon.Lemmas.BareCurves.Linear.SimpleKernel
import Canon.Lemmas.BareCurves.Linear.TubeStructure
import Canon.Lemmas.BareCurves.RealVolumes
import Canon.Lemmas.BareCurves.Value.Parts
import Canon.Lemmas.BareCurves.Value.SignLocal
import Canon.Lemmas.BareCurves.Value.SumSign
import Canon.Lemmas.Topology.ComponentCount
import Canon.Lemmas.Topology.FinitePieces

/-!
# Structures for which a curve has a given sign

Let `u` be an immersed holomorphic curve, each of whose components has an interior point in the open
set `U` that no other point of the curve meets.  Then the almost complex structure can be changed a
little, in a closed subset of `U` and not along `u`, so that `u` becomes regular with a given sign.
For one component, the equation along `u` is changed near the simple point to one whose kernel is a
line, which is passed transversally: the sign changes there.  The components are treated one by one.

## Main result

* `BareCurves.exists_structure_hasSignFor`.
-/

open AlgebraicTopology Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {i : M → X}

/-- Near a simple point all points of an immersed curve are simple. -/
theorem eventually_simple {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [BorderedRiemannSurface S] [CompactSpace S] {u : S → X} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    {q : S} (hq : q ∈ (𝓡∂ 2).interior S) (hi : Function.Injective (curveDeriv (E := E) u q))
    (hqu : ∀ q', u q' = u q → q' = q) : ∀ᶠ p in 𝓝 q, ∀ q', u q' = u p → q' = p := by
  obtain ⟨V, ρ, -, -, -, hρ⟩ := exists_retraction_of_immersion hu hq hi
  obtain ⟨G, hG, hGo, hqG⟩ := eventually_nhds_iff.1 hρ
  have h1 : (u '' Gᶜ)ᶜ ∈ 𝓝 (u q) :=
    (hGo.isClosed_compl.isCompact.image hu.continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨p, hp, h⟩ => hp (hqu p h ▸ hqG)
  filter_upwards [hGo.mem_nhds hqG, hu.continuous.continuousAt h1] with p hp h2 q' hq'
  have h3 : q' ∈ G := by
    by_contra h4
    exact h2 ⟨q', h4, hq'⟩
  rw [← hG q' h3, hq', hG p hp]

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- Two changes of an almost complex structure in disjoint closed sets give one. -/
theorem exists_isAlmostComplexStructure_of_disjoint {J₁ J₂ : EndoField E X}
    (h₁ : IsAlmostComplexStructure J₁) (h₂ : IsAlmostComplexStructure J₂) {K₁ K₂ : Set X}
    (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (hK : Disjoint K₁ K₂) (hJ₁ : ∀ x ∉ K₁, J₁ x = J x)
    (hJ₂ : ∀ x ∉ K₂, J₂ x = J x) : ∃ J' : EndoField E X, IsAlmostComplexStructure J' ∧
      (∀ x ∉ K₂, J' x = J₁ x) ∧ ∀ x ∉ K₁, J' x = J₂ x := by
  classical
  set J' : EndoField E X := fun x => if x ∈ K₁ then J₁ x else J₂ x
  have e₂ (x) (hx : x ∉ K₁) : J' x = J₂ x := if_neg hx
  have e₁ (x) (hx : x ∉ K₂) : J' x = J₁ x := by
    by_cases h : x ∈ K₁
    · exact if_pos h
    · rw [e₂ x h, hJ₁ x h, hJ₂ x hx]
  refine ⟨J', ⟨fun x => ?_, fun x => ?_⟩, e₁, e₂⟩
  · by_cases h : x ∈ K₁
    · rw [e₁ x (disjoint_left.1 hK h)]
      exact h₁.comp_self x
    · rw [e₂ x h]
      exact h₂.comp_self x
  · by_cases h : x ∈ K₁
    · refine (h₁.contMDiff x).congr_of_eventuallyEq ?_
      filter_upwards [hK₂.isOpen_compl.mem_nhds (disjoint_left.1 hK h)] with y hy
      rw [e₁ y hy]
    · refine (h₂.contMDiff x).congr_of_eventuallyEq ?_
      filter_upwards [hK₁.isOpen_compl.mem_nhds h] with y hy
      rw [e₂ y hy]

variable {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ} {J₀ : EndoField E X}
  (hcl : IsSpinTest closes) (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
  (hJ₀ : IsAlmostComplexStructure J₀) (hσ₀ : σ.IsTamed J₀) (hJ : IsAlmostComplexStructure J)
  (hσ : σ.IsTamed J) (hΩ : IsRealVolumeForm J i Ω) {ε : ℝ} (hε : 0 < ε)

include hcl hi hJ₀ hσ₀ hJ hσ hΩ hε

/-- A connected curve has either sign for some structures near the given one, which differ from it
in a small closed set only, and not along the curve. -/
theorem exists_hasSignFor_of_connectedSpace {u : BareMap (range i)} [ConnectedSpace u.carrier]
    (hu : u.IsHolomorphic fun _ => J)
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) {U : Set X} (hU : IsOpen U)
    {q : u.carrier} (hq : q ∈ (𝓡∂ 2).interior u.carrier) (hqU : u.toFun q ∈ U)
    (hqu : ∀ q', u.toFun q' = u.toFun q → q' = q) (s : ℤˣ) :
    ∃ J' : EndoField E X, IsAlmostComplexStructure J' ∧ σ.IsTamed J' ∧
      (∀ p, J' (u.toFun p) = J (u.toFun p)) ∧ (∃ K ⊆ U, IsClosed K ∧ ∀ x ∉ K, J' x = J x) ∧
      (∀ x, IsWithin σ J₀ ε x (J' x) (J x)) ∧ HasSignFor J' i closes u.toFun s := by
  have hB := isBorderedCurve_of_isHolomorphic hi hJ hσ hu hu'
  obtain ⟨w, f, hw, hw0, hf, -⟩ := hB.exists_closingFrames hcl
  obtain ⟨I, hI, -⟩ := hB.exists_adaptedRotation hw hw0 hf
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) 𝓘(ℝ, E)
  obtain ⟨K, hK, hqK, hKU⟩ := exists_compact_subset hU hqU
  obtain ⟨O, hOs, hO, hqO⟩ := eventually_nhds_iff.1
    (((((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).eventually_mem hq).and
      ((hu.1.continuous.tendsto q).eventually_mem (isOpen_interior.mem_nhds hqK))).and
        (eventually_simple hu.1 hq (hu' q) hqu))
  have hΩu := hΩ.isRealVolume hu.1
  obtain ⟨R, hR, κ, hκ, hκ0, hκR, hR1⟩ := exists_simpleKernel hB hI hΩu hO ⟨q, hqO⟩
  obtain ⟨r, hr⟩ := (eventually_hasSignFor_neg hcl hB hI hΩu (fun k => (hR k).1) hκ hκ0 hκR
    hR1).exists
  have h1 (k : Fin 2) := exists_structure_of_potential hJ₀ hσ₀ hσ hB hI
    (R := fun p => R 0 p + (![r, -r] k) • R 1 p)
    (fun w hw => (formSpace hB _).add_mem ((hR 0).1 w hw)
      ((formSpace hB _).smul_mem (![r, -r] k) ((hR 1).1 w hw)))
    isOpen_interior (U := interior K) (fun p hp => by
      have h2 : p ∈ O := by
        rcases tsupport_add _ _ hp with h | h
        · exact (hR 0).2 h
        · exact (hR 1).2 (tsupport_smul_subset_right (fun _ => ![r, -r] k) (R 1) h)
      exact ⟨(hOs p h2).1.1, (hOs p h2).1.2, (hOs p h2).2⟩) hε
  choose J' h2 h3 h4 h5 h6 h7 using h1
  have hu'' (k : Fin 2) : u.IsHolomorphic fun _ => J' k :=
    ⟨hu.1, fun p => (hu.2 p).trans (DFunLike.congr_fun (h4 k p).symm _)⟩
  obtain ⟨s', hs, hs'⟩ := hr J' fun k =>
    ⟨isBorderedCurve_of_isHolomorphic hi (h2 k) (h3 k) (hu'' k) hu', h4 k, h7 k⟩
  have h8 (k : Fin 2) (h : HasSignFor (J' k) i closes u.toFun s) :
      ∃ J' : EndoField E X, IsAlmostComplexStructure J' ∧ σ.IsTamed J' ∧
        (∀ p, J' (u.toFun p) = J (u.toFun p)) ∧ (∃ K ⊆ U, IsClosed K ∧ ∀ x ∉ K, J' x = J x) ∧
        (∀ x, IsWithin σ J₀ ε x (J' x) (J x)) ∧ HasSignFor J' i closes u.toFun s :=
    ⟨J' k, h2 k, h3 k, h4 k, ⟨K, hKU, hK.isClosed, fun x hx => h5 k x fun h => hx
      (interior_subset h)⟩, h6 k, h⟩
  rcases eq_or_ne s s' with rfl | h9
  · exact h8 0 hs
  · exact h8 1 (Int.units_ne_iff_eq_neg.1 h9 ▸ hs')

/-- **A curve has either sign** for some structures near the given one, which differ from it in a
small closed set only, and not along the curve. -/
theorem exists_structure_hasSignFor {u : BareMap (range i)} [hne : Nonempty u.carrier]
    (hu : u.IsHolomorphic fun _ => J)
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) {U : Set X} (hU : IsOpen U)
    (hUu : ∀ p, ∃ q ∈ connectedComponent p, q ∈ (𝓡∂ 2).interior u.carrier ∧ u.toFun q ∈ U ∧
      ∀ q', u.toFun q' = u.toFun q → q' = q) (s : ℤˣ) :
    ∃ J' : EndoField E X, IsAlmostComplexStructure J' ∧ σ.IsTamed J' ∧
      (∀ p, J' (u.toFun p) = J (u.toFun p)) ∧ (∃ K ⊆ U, IsClosed K ∧ ∀ x ∉ K, J' x = J x) ∧
      (∀ x, IsWithin σ J₀ ε x (J' x) (J x)) ∧ HasSignFor J' i closes u.toFun s := by
  induction hn : Nat.card (ConnectedComponents u.carrier) using Nat.strong_induction_on
    generalizing u U s with
  | _ n ih =>
    obtain ⟨p₀⟩ := hne
    have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
    have hO := isClopen_connectedComponent (x := p₀)
    obtain ⟨q, hq, hqi, hqU, hqu⟩ := hUu p₀
    by_cases h : connectedComponent p₀ = univ
    · have : ConnectedSpace u.carrier :=
        connectedSpace_iff_univ.2 (h ▸ isConnected_connectedComponent)
      exact exists_hasSignFor_of_connectedSpace hcl hi hJ₀ hσ₀ hJ hσ hΩ hε hu hu' hU hqi hqU hqu s
    let O : TopologicalSpace.Opens u.carrier := ⟨connectedComponent p₀, hO.isOpen⟩
    let O' : TopologicalSpace.Opens u.carrier := ⟨(connectedComponent p₀)ᶜ, hO.compl.isOpen⟩
    let u₁ : BareMap (range i) := part u O hO.isClosed fun _ _ hp => u.mapsTo_boundary hp
    let u₂ : BareMap (range i) := part u O' hO.compl.isClosed fun _ _ hp => u.mapsTo_boundary hp
    have : ConnectedSpace u₁.carrier :=
      isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    have : Nonempty u₂.carrier := (ne_univ_iff_exists_notMem _).1 h |>.elim fun p hp => ⟨⟨p, hp⟩⟩
    have hA {B : Set u.carrier} (hB : IsClosed B) : IsOpen (u.toFun '' B)ᶜ :=
      (hB.isCompact.image u.continuous_toFun).isClosed.isOpen_compl
    have hcard : Nat.card (ConnectedComponents u₂.carrier) < n := by
      have : Finite (ConnectedComponents (univ : Set u.carrier)) := by
        have := (Homeomorph.Set.univ u.carrier).isOpenEmbedding.locallyConnectedSpace
        have := isCompact_iff_compactSpace.1 (isCompact_univ (X := u.carrier))
        exact finite_of_compact_of_discrete
      rw [← hn, ← FinitePieces.card_connectedComponents_congr (Homeomorph.Set.univ u.carrier)]
      refine (card_connectedComponents_lt (subset_univ _)
        (compl_ne_univ.2 ⟨p₀, mem_connectedComponent⟩) fun p hp => ?_).2
      rw [connectedComponentIn_univ]
      exact hO.compl.connectedComponent_subset hp
    obtain ⟨J₁, h1, h2, h3, ⟨K₁, hKU₁, hK₁, h4⟩, h5, h6⟩ :=
      exists_hasSignFor_of_connectedSpace hcl hi hJ₀ hσ₀ hJ hσ hΩ hε (u := u₁)
        (isHolomorphic_part hu) (fun (p : O) => (mfderiv_part hu.1 p).symm ▸ hu' p)
        (hU.inter (hA hO.compl.isClosed))
        (q := ⟨q, hq⟩) ((𝓡∂ 2).interior_open (u := O).symm ▸ hqi)
        ⟨hqU, fun ⟨q', hq', h⟩ => hq' (hqu q' h ▸ hq)⟩ (fun (q' : O) h => Subtype.ext (hqu q' h)) s
    obtain ⟨J₂, h1', h2', h3', ⟨K₂, hKU₂, hK₂, h4'⟩, h5', h6'⟩ :=
      ih _ hcard (u := u₂) (isHolomorphic_part hu)
        (fun (p : O') => (mfderiv_part hu.1 p).symm ▸ hu' p)
        ((hU.inter hK₁.isOpen_compl).inter (hA hO.isClosed)) (fun (p : O') => by
          obtain ⟨q, hq, hqi, hqU, hqu⟩ := hUu p
          have hpO : connectedComponent p.1 ⊆ O' := hO.compl.connectedComponent_subset p.2
          exact ⟨⟨q, hpO hq⟩, (isPreconnected_connectedComponent.preimage_of_isOpenMap
            Subtype.val_injective O'.isOpen.isOpenMap_subtype_val (by simpa using hpO)
              ).subset_connectedComponent mem_connectedComponent hq,
            (𝓡∂ 2).interior_open (u := O').symm ▸ hqi, ⟨⟨hqU, fun h =>
              (hKU₁ h).2 ⟨q, hpO hq, rfl⟩⟩, fun ⟨q', hq', h⟩ => hpO hq (hqu q' h ▸ hq')⟩,
            fun (q' : O') h => Subtype.ext (hqu q' h)⟩) 1 rfl
    obtain ⟨J', h7, h8, h9⟩ := exists_isAlmostComplexStructure_of_disjoint h1 h1' hK₁ hK₂
      (disjoint_left.2 fun x hx hx' => (hKU₂ hx').1.2 hx) h4 h4'
    have h10 (p : O) : u.toFun p ∉ K₂ := fun h => (hKU₂ h).2 ⟨p, p.2, rfl⟩
    have h11 (p : O') : u.toFun p ∉ K₁ := fun h => (hKU₁ h).2 ⟨p, p.2, rfl⟩
    have h12 (x : X) : J' x = J₁ x ∨ J' x = J₂ x := by
      by_cases hx : x ∈ K₁
      · exact .inl (h8 x fun h => (hKU₂ h).1.2 hx)
      · exact .inr (h9 x hx)
    obtain ⟨e, he, hue⟩ := isIsomorphic_sum_part u (O := O) (O' := O') isCompl_compl
      (hc := hO.isClosed) (hc' := hO.compl.isClosed) (h := fun _ _ hp => u.mapsTo_boundary hp)
      (h' := fun _ _ hp => u.mapsTo_boundary hp)
    refine ⟨J', h7, ⟨h7, fun x v hv => ?_⟩, fun p => ?_, ⟨K₁ ∪ K₂, union_subset
      (hKU₁.trans inter_subset_left) (hKU₂.trans (inter_subset_left.trans inter_subset_left)),
        hK₁.union hK₂, fun x hx => ?_⟩, fun x => ?_, ?_⟩
    · rcases h12 x with h | h
      · exact h ▸ h2 x v hv
      · exact h ▸ h2' x v hv
    · by_cases hp : p ∈ O
      · exact (h8 _ (h10 ⟨p, hp⟩)).trans (h3 ⟨p, hp⟩)
      · exact (h9 _ (h11 ⟨p, hp⟩)).trans (h3' ⟨p, hp⟩)
    · rw [h9 x fun h => hx (.inl h), h4' x fun h => hx (.inr h)]
    · rcases h12 x with h | h
      · exact h ▸ h5 x
      · exact h ▸ h5' x
    · rw [← hue, ← mul_one s]
      refine HasSignFor.comp (.sumElim (h6.congr ?_) (h6'.congr ?_)) he
      · filter_upwards [hK₂.isOpen_compl.mem_nhdsSet.2 (range_subset_iff.2 h10)] with x hx
        exact h8 x hx
      · filter_upwards [hK₁.isOpen_compl.mem_nhdsSet.2 (range_subset_iff.2 h11)] with x hx
        exact h9 x hx

end BareCurves
