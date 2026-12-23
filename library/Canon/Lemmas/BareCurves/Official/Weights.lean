/-
The weights of the solutions of perturbations for skein-valued counts.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Count
import Canon.Lemmas.BareCurves.Chain.Basic
import Canon.Lemmas.BareCurves.Official.Perturbations
import Canon.Lemmas.BareCurves.Value.Brane
import Canon.Lemmas.BareCurves.Value.SignLocal

/-!
# Weights

A perturbation in the sense of `SkeinCount.Perturbation` is a family without parameters, and its
solutions have the same weights in both senses.

## Main result

* `BareCurves.hasWeight_ofPerturbation_iff`: the weights agree.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The maps near one with values in an open set have values there. -/
theorem eventually_approach_mem {X : Type} [TopologicalSpace X] {L : Set X} {u : BareMap L}
    (P : Finset u.carrier) {V : Set X} (hV : IsOpen V) (hu : ∀ p, u.toFun p ∈ V) :
    ∀ᶠ q in u.approach P, ∀ p, q.1.toFun p ∈ V := by
  filter_upwards [BareMap.eventually_isCloseOff (u := u) (P := P) isOpen_univ (subset_univ _)
    (isOpen_univ.prod hV) (fun p => ⟨trivial, hu p⟩) one_pos] with q hq p
  obtain ⟨_, -, h⟩ := hq.2.2 p (by simp)
  exact h.2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- One almost complex structure on some components of `X` and another one on the others. -/
theorem exists_isAlmostComplexStructure_eq {J₁ : EndoField E X} {V : Set X} (hV : IsClopen V)
    (hJ : IsAlmostComplexStructure J) (hJ₁ : IsAlmostComplexStructure J₁) :
    ∃ J₂ : EndoField E X, IsAlmostComplexStructure J₂ ∧ (∀ x ∈ V, J₂ x = J₁ x) ∧
      ∀ x ∉ V, J₂ x = J x := by
  classical
  refine ⟨fun x => if x ∈ V then J₁ x else J x, ⟨fun x => ?_, fun x => ?_⟩,
    fun x hx => if_pos hx, fun x hx => if_neg hx⟩
  · by_cases hx : x ∈ V
    · simpa only [if_pos hx] using hJ₁.comp_self x
    · simpa only [if_neg hx] using hJ.comp_self x
  · by_cases hx : x ∈ V
    · refine (hJ₁.contMDiff x).congr_of_eventuallyEq ?_
      filter_upwards [hV.isOpen.mem_nhds hx] with y hy
      simp only [if_pos hy]
    · refine (hJ.contMDiff x).congr_of_eventuallyEq ?_
      filter_upwards [hV.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp only [if_neg hy]

variable [FiniteDimensional ℝ E] [T2Space X] {F : Set ℂ} [ConnectedSpace (thickening F)]
  {i : thickening F → X} {p₀ : OrientedFrameBundle (thickeningOrientation F)}
  {𝔰 : SpinStructureB _ p₀} {Λ : Perturbation σ J (range i)} {u : BareMap (range i)} {w : ℚ}

/-- **The weights** of a solution for a perturbation and for the family that it is agree. -/
theorem hasWeight_ofPerturbation_iff (hi : σ.IsLagrangianEmbedding (𝓡 3) i) :
    HasWeight (spinTest 𝔰) (StaticFamily.ofPerturbation Λ) () u w ↔
      SkeinCount.HasWeight 𝔰 Λ u w := by
  constructor
  · rintro ⟨J', ε, ⟨hJ', O, hu, hO, hOJ⟩, hk, hs, rfl⟩
    have := ChartedSpace.locallyConnectedSpace E X
    let V : Set X := ⋃ p, connectedComponent (u.toFun p)
    have hVo : IsOpen V := isOpen_iUnion fun p => isOpen_connectedComponent
    have hVm {x y : X} (hx : x ∈ V) (hy : y ∈ connectedComponent x) : y ∈ V := by
      obtain ⟨p, hp⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨p, connectedComponent_eq hp ▸ hy⟩
    have hV : IsClopen V := ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx =>
      mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent) fun y hy h =>
        hx (hVm h (connectedComponent_eq hy ▸ mem_connectedComponent))), hVo⟩
    have huV (p : u.carrier) : u.toFun p ∈ V := mem_iUnion.2 ⟨p, mem_connectedComponent⟩
    -- the order of the branches at `u`
    obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin Λ.number), ∀ k, u.IsHolomorphic (Λ.branch u k) →
        ∀ p, ∀ x ∈ connectedComponent (u.toFun p), Λ.branch u (π k) p x = J' k () x :=
      hOJ ((), u) hu
    have hπk : MapsTo π {k | u.IsHolomorphic (Λ.branch u k)} {k | u.IsHolomorphic (Λ.branch u k)} :=
      fun k hk => (isHolomorphic_congr fun p => hπ k hk p _ mem_connectedComponent).2
        (hs k hk).isHolomorphic
    have hπs {k} (hk : u.IsHolomorphic (Λ.branch u k)) : u.IsHolomorphic (Λ.branch u (π.symm k)) :=
      Equiv.Perm.perm_symm_mapsTo_of_mapsTo π hπk hk
    have hex (k : Fin Λ.number) : ∃ J₂ : EndoField E X, u.IsHolomorphic (Λ.branch u k) →
        IsAlmostComplexStructure J₂ ∧ (∀ x ∈ V, J₂ x = J' (π.symm k) () x) ∧
          ∀ x ∉ V, J₂ x = J x := by
      by_cases hk : u.IsHolomorphic (Λ.branch u k)
      · exact (exists_isAlmostComplexStructure_eq hV Λ.isTamed.toIsAlmostComplexStructure
          (hJ' _ (hπs hk)).self_of_nhds).imp fun _ h _ => h
      · exact ⟨J, fun h => absurd h hk⟩
    choose J₂ h₂ using hex
    have hπ' {k} (hk : u.IsHolomorphic (Λ.branch u k)) (p) (x)
        (hx : x ∈ connectedComponent (u.toFun p)) : Λ.branch u k p x = J₂ k x := by
      have h1 := hπ _ (hπs hk) p x hx
      rw [π.apply_symm_apply] at h1
      exact h1.trans ((h₂ k hk).2.1 x (hVm (huV p) hx)).symm
    refine ⟨hk, J₂, fun k => ε (π.symm k), fun k hk => ⟨hπ' hk,
      (hasSign_iff_hasSignFor _ _ _ _ _).2 ⟨(h₂ k hk).1, ⟨σ, ⟨(h₂ k hk).1, fun x => ?_⟩, hi⟩,
        inferInstance, (hs _ (hπs hk)).congr ?_⟩⟩, ⟨{v | ((), v) ∈ O ∧ ∀ p, v.toFun p ∈ V},
          fun v hv P => ?_, ⟨hu, huV⟩, fun v hv => ?_⟩, ?_⟩
    · by_cases hx : x ∈ V
      · obtain ⟨p, hp⟩ := mem_iUnion.1 hx
        rw [← hπ' hk p x hp]
        exact Λ.isTamed_branch u k p x
      · rw [(h₂ k hk).2.2 x hx]
        exact Λ.isTamed x
    · filter_upwards [hVo.mem_nhdsSet.2 (range_subset_iff.2 huV)] with x hx
      exact (h₂ k hk).2.1 x hx
    · obtain ⟨Q, -, hQ⟩ := v.exists_map_approach_le P
      have h1 : Tendsto (fun q => ((), q)) (nearly σ J v Q) (𝓝 () ×ˢ nearly σ J v Q) :=
        tendsto_const_nhds.prodMk tendsto_id
      have h2 : ∀ᶠ v' in (v.exactApproach Q).map Sigma.fst, v'.IsNearlyHolomorphic σ J →
          ((), v') ∈ O :=
        eventually_map.2 (eventually_inf_principal.1 (h1.eventually (hO ((), v) hv.1 Q)))
      filter_upwards [eventually_map.1 (hQ h2), eventually_approach_mem P hVo hv.2] with q hq hq'
        hqσ
      exact ⟨hq hqσ, hq'⟩
    · obtain ⟨π', hπ'⟩ := hOJ ((), v) hv.1
      exact ⟨π.symm.trans π', fun k hk p x hx => (hπ' _ (hπs hk) p x hx).trans
        ((h₂ k hk).2.1 x (hVm (hv.2 p) hx)).symm⟩
    · refine congrArg (fun z : ℤ => (z : ℚ) / Λ.number) ((finsum_comp_equiv π.symm).symm.trans
        (finsum_congr fun k => finsum_congr_Prop (propext ⟨fun h => ?_, hπs⟩) fun _ => rfl))
      simpa using hπk h
  · rintro ⟨hk, J', ε, hs, ⟨O, hO, hu, hOJ⟩, rfl⟩
    have hs' k (hk : u.IsHolomorphic (Λ.branch u k)) :=
      (hasSign_iff_hasSignFor _ _ _ _ _).1 (hs k hk).2
    refine ⟨fun k _ => J' k, ε, ⟨fun k hk => .of_forall fun _ => (hs' k hk).1, {q | q.2 ∈ O}, hu,
      fun q hq P => ?_, fun q hq => hOJ q.2 hq⟩, hk, fun k hk => (hs' k hk).2.2.2, rfl⟩
    have h1 : ∀ᶠ q' in nearly σ J q.2 P, q'.1 ∈ O :=
      (eventually_inf_principal.2 (hO q.2 hq P)).filter_mono
        (inf_le_inf_right _ (BareMap.exactApproach_le_approach P))
    exact tendsto_snd.eventually h1

end BareCurves

end
