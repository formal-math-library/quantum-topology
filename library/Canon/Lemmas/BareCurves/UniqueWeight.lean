/-
Lemmas only: a solution of a perturbation has at most one weight.
-/
import Canon.Lemmas.BareCurves.BorderedCurve
import Canon.Lemmas.BareCurves.Chain.Basic
import Canon.Lemmas.BareCurves.Linear.CurveSign
import Canon.Lemmas.BareCurves.Value.SignLocal
import Canon.Lemmas.BareCurves.Value.SplitFamily

/-!
# Weights are unique

The branches of a family near a regular solution `u` do not depend on the map.  At `u` itself they
are the branches that `u` solves, in another order.

## Main results

* `BareCurves.HasWeight.exists_eq`: the frozen structures in the order of the branches.
* `BareCurves.HasWeight.unique`: **the weight of a solution** is unique.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The points that are connected with points of a set form an open and closed set. -/
theorem isClopen_iUnion_connectedComponent {X ι : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] (f : ι → X) : IsClopen (⋃ p, connectedComponent (f p)) := by
  refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_),
    isOpen_iUnion fun _ => isOpen_connectedComponent⟩
  filter_upwards [isOpen_connectedComponent.mem_nhds mem_connectedComponent] with y hy hy'
  obtain ⟨p, hp⟩ := mem_iUnion.1 hy'
  refine hx (mem_iUnion.2 ⟨p, ?_⟩)
  rw [connectedComponent_eq hp, ← connectedComponent_eq hy]
  exact mem_connectedComponent

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {T : Type} [TopologicalSpace T] {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X}
  {Λ : Family σ J J₀ (range i)} {t : T} {u : BareMap (range i)} {w w' : ℚ}

/-- The frozen structures near a regular solution, in the order of its branches. -/
theorem HasWeight.exists_eq (h : HasWeight closes Λ t u w) :
    ∃ (J' : Fin Λ.number → T → EndoField E X) (ε : Fin Λ.number → ℤˣ), Λ.IsFrozenNear t u J' ∧
      (∀ k, u.IsHolomorphic (Λ.branch t u k) →
        (∀ p, ∀ x ∈ connectedComponent (u.toFun p), Λ.branch t u k p x = J' k t x) ∧
          HasSignFor (J' k t) i closes u.toFun (ε k)) ∧
      w = (∑ᶠ (k) (_ : u.IsHolomorphic (Λ.branch t u k)), (ε k : ℤ) : ℤ) / Λ.number := by
  obtain ⟨J', ε, ⟨hJ', O, huO, hO, hOJ⟩, -, hε, rfl⟩ := h
  obtain ⟨π, hπ⟩ := hOJ _ huO
  have h1 (k) (hk : u.IsHolomorphic (Λ.branch t u k)) : u.IsHolomorphic (Λ.branch t u (π k)) :=
    (isHolomorphic_congr fun p => hπ k hk p _ mem_connectedComponent).2 (hε k hk).isHolomorphic
  have h2 (k) (hk : u.IsHolomorphic (Λ.branch t u k)) :
      u.IsHolomorphic (Λ.branch t u (π.symm k)) :=
    Equiv.Perm.perm_symm_mapsTo_of_mapsTo π (s := {k | u.IsHolomorphic (Λ.branch t u k)}) h1 hk
  refine ⟨fun k => J' (π.symm k), fun k => ε (π.symm k),
    ⟨fun k hk => hJ' _ (h2 k hk), O, huO, hO, fun q hq => ?_⟩,
    fun k hk => ⟨fun p x hx => ?_, hε _ (h2 k hk)⟩, ?_⟩
  · obtain ⟨π', hπ'⟩ := hOJ q hq
    exact ⟨π.symm.trans π', fun k hk => hπ' _ (h2 k hk)⟩
  · have h3 := hπ _ (h2 k hk) p x hx
    rwa [π.apply_symm_apply] at h3
  · have h3 (k) : u.IsHolomorphic (Λ.branch t u (π k)) ↔ u.IsHolomorphic (Λ.branch t u k) :=
      ⟨fun h => by simpa using h2 _ h, h1 k⟩
    congr 2
    refine Eq.trans (finsum_congr fun k => ?_) (finsum_comp_equiv π
      (f := fun k => ∑ᶠ _ : u.IsHolomorphic (Λ.branch t u k), (ε (π.symm k) : ℤ)))
    simp only [h3, π.symm_apply_apply]

/-- **The weight of a solution** is unique. -/
theorem HasWeight.unique [FiniteDimensional ℝ E] (h : HasWeight closes Λ t u w)
    (h' : HasWeight closes Λ t u w') (hc : IsSpinTest closes)
    (hi : (σ t).IsLagrangianEmbedding (𝓡 3) i) (hJ₀ : IsAlmostComplexStructure (J₀ t))
    (hσ₀ : (σ t).IsTamed (J₀ t))
    (hu : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) : w = w' := by
  classical
  obtain ⟨J', ε, ⟨hJ', -⟩, hε, rfl⟩ := h.exists_eq
  obtain ⟨J'', ε', -, hε', rfl⟩ := h'.exists_eq
  obtain ⟨K, -, hK, hΛ⟩ := Λ.exists_support
  have := ChartedSpace.locallyConnectedSpace E X
  let U : Set X := ⋃ p, connectedComponent (u.toFun p)
  have hU : IsClopen U := isClopen_iUnion_connectedComponent u.toFun
  have hUu : ∀ᶠ x in 𝓝ˢ (range u.toFun), x ∈ U := hU.isOpen.mem_nhdsSet.2
    (range_subset_iff.2 fun p => mem_iUnion.2 ⟨p, mem_connectedComponent⟩)
  congr 2
  refine finsum_congr fun k => finsum_congr fun hk => congrArg (fun s : ℤˣ => (s : ℤ)) ?_
  obtain ⟨h1, h2⟩ := hε k hk
  obtain ⟨h3, h4⟩ := hε' k hk
  have h5 : HasSignFor (U.piecewise (J' k t) (J₀ t)) i closes u.toFun (ε k) :=
    h2.congr (hUu.mono fun x hx => piecewise_eq_of_mem _ _ _ hx)
  have h6 : HasSignFor (U.piecewise (J' k t) (J₀ t)) i closes u.toFun (ε' k) := by
    refine h4.congr (hUu.mono fun x hx => ?_)
    obtain ⟨p, hp⟩ := mem_iUnion.1 hx
    rw [piecewise_eq_of_mem _ _ _ hx, ← h1 p x hp, h3 p x hp]
  have h7 (m : M) : U.piecewise (J' k t) (J₀ t) (i m) = J₀ t (i m) := by
    by_cases hm : i m ∈ U
    · obtain ⟨p, hp⟩ := mem_iUnion.1 hm
      rw [piecewise_eq_of_mem _ _ _ hm, ← h1 p _ hp]
      exact hΛ t u k p _ fun h => hK.le_bot ⟨h, mem_range_self m⟩
    · exact piecewise_eq_of_notMem _ _ _ hm
  have h8 : IsBorderedCurve (U.piecewise (J' k t) (J₀ t)) i u.toFun :=
    { isAlmostComplexStructure := isAlmostComplexStructure_piecewise hU (hJ' k hk).self_of_nhds hJ₀
      finrank_eq := by rw [hi.2.1, finrank_euclideanSpace_fin]
      isSmoothEmbedding := FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 hi.1
      isTotallyReal := fun m v w h => eq_zero_of_threefoldDeriv_eq hi hσ₀ (h.trans (congrArg
        (fun A : E →L[ℝ] E => A (threefoldDeriv i m w)) (h7 m)))
      contMDiff := hk.1
      isHolomorphic := h5.1
      injective := hu
      mapsTo := u.mapsTo_boundary }
  exact eq_of_hasSignFor h8 hc h5 h6

end BareCurves
