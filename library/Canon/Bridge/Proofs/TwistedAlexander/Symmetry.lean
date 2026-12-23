/-
The symmetry of the Alexander polynomial of a class of a 3-manifold bounded by tori.
-/
import Canon.Bridge.Proofs.TwistedAlexander.SymmetryTori
import Canon.Lemmas.Alexander.CyclicCover
import Canon.Lemmas.Covering.CircleFibreProduct
import Canon.Lemmas.CyclicCover.EndHomotopy
import Canon.Lemmas.Duality.Oriented.PairingCohomology
import Canon.Lemmas.FundamentalGroup.BasePointCharacter
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.InteriorPush
import Canon.Lemmas.LaurentPolynomial.SymmetryTransfer
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.SingularHomology.MonodromyLift
import Canon.Lemmas.Surface.InteriorModelUnoriented

/-!
# The symmetry of the Alexander polynomial

The interior of a compact oriented 3-manifold bounded by tori is the complement of the boundary,
with ends `ℝ × torus`.  A class onto the integers with non-zero order is non-trivial on each
torus, so some loop of translations of each torus lifts to the same positive power of the deck
transformation of the infinite cyclic cover of the interior, and Milnor's duality makes the
characteristic polynomial of the deck transformation self-reciprocal.

## Main results

* `CyclicCovering.lift_apply_one_eq`: the end of a lift of a loop from its monodromy.
* `Manifold3.BoundaryTori.associated_invert_of_isOrder`: the symmetry.
-/

open Alexander AlgebraicTopology LaurentPolynomial Module Set Topology
open scoped Manifold ContDiff unitInterval TensorProduct

noncomputable section

namespace CyclicCovering

/-- A lift of a loop ends at the translate of its start by the value of the monodromy character
on the loop, carried to the base point along any path. -/
theorem lift_apply_one_eq {E X : Type} [TopologicalSpace X] [TopologicalSpace E] [AddAction ℤ E]
    [PathConnectedSpace E] {p : E → X} (hp : IsAddQuotientCoveringMap p ℤ) (e : E) {b : X}
    (l : Path b b) {n : ℤ}
    (h : ∀ ζ : Path b (p e), Hurewicz.monodromyInt hp e
      (FundamentalGroup.fundamentalGroupMulEquivOfPath ζ
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))) = Multiplicative.ofAdd n)
    (γ : C(I, E)) (hγ : ∀ s, p (γ s) = l s) : γ 1 = n +ᵥ γ 0 := by
  obtain ⟨m, hm⟩ := hp.apply_eq_iff_mem_orbit.1
    (show p (γ 1) = p (γ 0) by rw [hγ, hγ, l.target, l.source])
  have hm' : m +ᵥ γ 0 = γ 1 := hm
  let c : Path e (γ 0) := PathConnectedSpace.somePath _ _
  let ζ : Path b (p e) := ((c.map hp.continuous).symm).cast (by rw [hγ, l.source]) rfl
  let g : Path (γ 0) (m +ᵥ γ 0) := ⟨γ, rfl, hm'.symm⟩
  let L : Path e (m +ᵥ e) :=
    c.trans (g.trans (c.map (hp.continuous_const_vadd m)).symm)
  have h1 := h ζ
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply] at h1
  change Hurewicz.monodromyInt hp e
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (ζ.symm.trans (l.trans ζ)))) = _ at h1
  rw [Hurewicz.monodromyInt_fromPath_of_lift hp e _ m L fun t => by
    simp only [L, Path.trans_apply]
    split_ifs <;> simp [ζ, g, hγ, hp.map_vadd, Path.symm_apply]] at h1
  rw [← hm', show m = n from Multiplicative.ofAdd.injective h1]

end CyclicCovering

namespace Alexander

/-- The rational characters of the Alexander module of a covering with finite dimensional first
homology are finite dimensional. -/
theorem finiteDimensional_of_finite_homology {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    [AddAction ℤ E] [PathConnectedSpace E] {p : E → X} (hp : IsAddQuotientCoveringMap p ℤ) (e : E)
    [Module.Finite ℚ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) 1).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of E))] :
    FiniteDimensional ℚ (Alexander.Module (Hurewicz.monodromyInt hp e)⁻¹
      (surjective_inv (Hurewicz.monodromyInt_surjective hp e)) →+ ℚ) := by
  set ψ := (Hurewicz.monodromyInt hp e)⁻¹ with hψ
  have hN : (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range = ψ.ker :=
    ((ker_inv _).trans (Hurewicz.ker_monodromyInt hp e)).symm
  let Ψ := Hurewicz.coveringHomologyEquiv (A₀ := ModuleCat.of ℚ ℚ) (LinearEquiv.refl ℚ ℚ)
    hp.toMultiplicative e ψ.ker hN
  have := Module.Finite.equiv Ψ
  let L : (Additive (Abelianization ψ.ker) →+ ℚ) →ₗ[ℚ]
      Module.Dual ℚ (ℚ ⊗[ℤ] Additive (Abelianization ψ.ker)) :=
    { toFun := fun f => LinearMap.liftBaseChange ℚ f.toIntLinearMap
      map_add' := fun f g => LinearMap.restrictScalars_injective ℤ
        (TensorProduct.ext' fun a x => by simp [mul_add])
      map_smul' := fun a f => LinearMap.restrictScalars_injective ℤ
        (TensorProduct.ext' fun c x => by simp; ring) }
  refine FiniteDimensional.of_injective L fun f g hfg => AddMonoidHom.ext fun x => ?_
  have h1 : LinearMap.liftBaseChange ℚ f.toIntLinearMap (1 ⊗ₜ[ℤ] x) =
      LinearMap.liftBaseChange ℚ g.toIntLinearMap (1 ⊗ₜ[ℤ] x) := LinearMap.congr_fun hfg _
  simpa using h1

end Alexander

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- The symmetry, for a given infinite cyclic covering of the interior. -/
theorem BoundaryTori.associated_invert_of_covering (o : Manifold.Orientation (𝓡∂ 3) M) {k : ℕ}
    (τ : BoundaryTori M k) {E : Type} [TopologicalSpace E] [AddAction ℤ E] [PathConnectedSpace E]
    {p : E → ↥((𝓡∂ 3).boundary M)ᶜ} (hp : IsAddQuotientCoveringMap p ℤ) (e : E)
    (hι : Function.Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥((𝓡∂ 3).boundary M)ᶜ, M)) (p e)))
    (ψ : FundamentalGroup M (p e : M) →* Multiplicative ℤ) (hψ : Function.Surjective ψ)
    (hval : ψ.comp (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥((𝓡∂ 3).boundary M)ᶜ, M)) (p e)) =
      (Hurewicz.monodromyInt hp e)⁻¹)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module ψ hψ) Δ) (h0 : Δ ≠ 0) :
    Associated (invert Δ) Δ := by
  classical
  set ι : C(↥((𝓡∂ 3).boundary M)ᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let ε := MulEquiv.ofBijective (FundamentalGroup.map ι (p e)) hι
  have hsurj := surjective_inv (Hurewicz.monodromyInt_surjective hp e)
  obtain ⟨hfin, hass⟩ := Alexander.associated_charpoly_vadd_of_isOrder hp e
    ((Alexander.isOrder_congr _ hsurj ψ hψ ε hval Δ).2 hΔ) h0
  have := Alexander.finiteDimensional_of_finite_homology hp e
  let εh : (Alexander.Module (Hurewicz.monodromyInt hp e)⁻¹ hsurj →+ ℚ) ≃ₗ[ℚ]
      (Alexander.Module ψ hψ →+ ℚ) :=
    { (Alexander.Module.congr _ hsurj ψ hψ ε hval).toAddEquiv.addMonoidHomCongrLeft with
      map_smul' := fun _ _ => rfl }
  have : FiniteDimensional ℚ (Alexander.Module ψ hψ →+ ℚ) := εh.finiteDimensional
  -- the end
  let W : TopologicalSpace.Opens M :=
    ⟨((𝓡∂ 3).boundary M)ᶜ, (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl⟩
  obtain ⟨β, s, hβ, hclosed, hcpt, hs, hsh⟩ := τ.exists_end_interior W rfl
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.isTopologicalManifold_of_forall_exists_chart fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  have := hM.pathConnectedSpace
  -- the orientation of the interior
  have hint : ∀ x : W, (𝓡∂ (2 + 1)).IsInteriorPoint x := fun x =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2
      ((ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right x.2)
  have : IsManifold (𝓡∂ (2 + 1)) 1 W := IsManifold.of_le (n := ∞) (by simp)
  have hO : IsOrientation fun (z : singularChain W (2 + 1)) x =>
      Manifold.IsLocalCycleAt (o.restrictOpens W) z x :=
    Manifold.isOrientation_isLocalCycleAt _ finrank_euclideanSpace_fin (by norm_num) hint
  have : LocallyCompactSpace (EuclideanHalfSpace 3) := (𝓡∂ 3).locallyCompactSpace
  have : LocallyCompactSpace ↥((𝓡∂ 3).boundary M)ᶜ :=
    ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 3) W
  have : ParacompactSpace ↥((𝓡∂ 3).boundary M)ᶜ := inferInstance
  let _ : ChartedSpace (EuclideanHalfSpace 3) ↥((𝓡∂ 3).boundary M)ᶜ :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 3) W)
  let hloc : IsLocalHomeomorph (p : E → W) := hp.isCoveringMap.isLocalHomeomorph
  let : ChartedSpace (EuclideanHalfSpace 3) E := hloc.pullbackChartedSpace
  have : LocallyCompactSpace E := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 3) E
  have : LocallyPathConnectedSpace E :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) E
  have := hp.isCoveringMap.t2Space
  have := hp.toContinuousConstVAdd
  obtain ⟨P, hPi, hPs, hPT⟩ := Oriented.exists_cohomologyCupPairing_of_isLocalHomeomorph
    (n := 3) three_ne_zero hO hloc
  -- the translations of the tori
  let η : ∀ i, Path (τ.torus i (1, 1)) (p e : M) := fun i => PathConnectedSpace.somePath _ _
  choose δ hδ using fun i => τ.exists_map_ne_one_of_finiteDimensional o ψ hψ i (η i)
  set a : Fin k → ℤ := fun i => (ψ (FundamentalGroup.fundamentalGroupMulEquivOfPath (η i)
    (FundamentalGroup.map ⟨τ.torus i, (τ.isEmbedding i).continuous⟩ (1, 1) (δ i)))).toAdd
  set d : ℕ := ∏ i, (a i).natAbs
  have hd : 0 < d := Finset.prod_pos fun i _ => Int.natAbs_pos.2 fun h =>
    hδ i (Multiplicative.toAdd.injective h)
  have hdvd : ∀ i, a i ∣ -(d : ℤ) := fun i => dvd_neg.2 (Int.natAbs_dvd.1
    (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))))
  choose r hr using hdvd
  choose γ hγ using fun i =>
    Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath (δ i ^ r i))
  have hφ : ∀ i, ψ (FundamentalGroup.fundamentalGroupMulEquivOfPath (η i)
      (FundamentalGroup.map ⟨τ.torus i, (τ.isEmbedding i).continuous⟩ (1, 1) (δ i ^ r i))) =
      Multiplicative.ofAdd (-(d : ℤ)) := fun i => by
    rw [map_zpow, map_zpow, map_zpow]
    refine Multiplicative.toAdd.injective ?_
    rw [toAdd_zpow, toAdd_ofAdd, hr i, smul_eq_mul, mul_comm]
  let ρ : C(I × (Fin k × (Circle × Circle)), Fin k × (Circle × Circle)) :=
    ⟨fun z => (z.2.1, z.2.2 * γ z.2.1 z.1), by
      have hγc : Continuous fun q : Fin k × I => γ q.1 q.2 :=
        continuous_prod_of_discrete_left.2 fun i => (γ i).continuous
      exact (continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).mul
          (hγc.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)))⟩
  let β' : C(ℝ × (Fin k × (Circle × Circle)), ↥((𝓡∂ 3).boundary M)ᶜ) := β
  let F : C(I × (ℝ × (Fin k × (Circle × Circle))), ↥((𝓡∂ 3).boundary M)ᶜ) :=
    ⟨fun z => β' (z.2.1, ρ (z.1, z.2.2)), by fun_prop⟩
  have hmono : ∀ (t : ℝ) (v : Fin k × (Circle × Circle)) (g : C(I, E)),
      (∀ u, p (g u) = β' (t, ρ (u, v))) → g 1 = (d : ℤ) +ᵥ g 0 := by
    rintro t ⟨i, w⟩ g hg
    refine CyclicCovering.lift_apply_one_of_joined hp F (fun y => ?_)
      (y := (-1, (i, (1, 1)))) (y' := (t, (i, w))) ?_ ?_ g hg
    · show β' (y.1, (y.2.1, y.2.2 * γ y.2.1 1)) = β' (y.1, (y.2.1, y.2.2 * γ y.2.1 0))
      rw [(γ _).source, (γ _).target]
    · exact ⟨(PathConnectedSpace.somePath t (-1)).prod
        ((Path.refl i).prod (PathConnectedSpace.somePath w (1, 1)))⟩
    intro g hg
    -- the loop on the torus pushed into the interior
    let s' : C(M, ↥((𝓡∂ 3).boundary M)ᶜ) := s
    let l := (γ i).map (f := fun u => s' (τ.torus i u))
      (s'.continuous.comp (τ.isEmbedding i).continuous)
    refine CyclicCovering.lift_apply_one_eq hp e l (fun ζ => ?_) g fun u => ?_
    · have h1 : Hurewicz.monodromyInt hp e (FundamentalGroup.fundamentalGroupMulEquivOfPath ζ
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))) =
          (ψ (FundamentalGroup.map ι (p e) (FundamentalGroup.fundamentalGroupMulEquivOfPath ζ
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)))))⁻¹ := by
        rw [show ∀ x, ψ (FundamentalGroup.map ι (p e) x) =
          (Hurewicz.monodromyInt hp e x)⁻¹ from DFunLike.congr_fun hval, inv_inv]
      obtain ⟨H⟩ := hsh
      let T₀ : C(Circle × Circle, M) := ⟨τ.torus i, (τ.isEmbedding i).continuous⟩
      have hcl : FundamentalGroup.map ι (s' (τ.torus i (1, 1)))
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
          FundamentalGroup.map (ι.comp s') (τ.torus i (1, 1))
            (FundamentalGroup.map T₀ (1, 1) (δ i ^ r i)) := by
        rw [show δ i ^ r i = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ i)) from
          (congrArg FundamentalGroup.fromPath (hγ i)).symm]
        rfl
      rw [h1, FundamentalGroup.map_fundamentalGroupMulEquivOfPath, hcl,
        FundamentalGroup.map_eq_mulEquivOfPath_evalAt (f := ContinuousMap.id M) (f' := ι.comp s') H,
        ← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
      refine (congrArg (·⁻¹) (FundamentalGroup.apply_mulEquivOfPath_eq ψ _ (η i) _)).trans ?_
      rw [FundamentalGroup.map_id_apply, hφ, ← ofAdd_neg, neg_neg]
    · rw [hg u]
      show β' (-1, (i, (1 : Circle × Circle) * γ i u)) = s' (τ.torus i (γ i u))
      rw [one_mul]
      exact (hs (i, γ i u)).symm
  have hnear := CyclicCovering.isDeckHomotopicNear_of_end hp β' hβ hclosed hcpt ρ
    (fun v => by
      show (v.1, v.2 * γ v.1 0) = v
      rw [(γ _).source]
      exact Prod.ext rfl (mul_one v.2)) hmono
  have key := CyclicCovering.associated_invert_toLaurent_charpoly_of_isDeckHomotopicNear hp
    (Homeomorph.vadd (1 : ℤ)) (fun _ => rfl) hPi hPs (hPT _ fun x => hp.map_vadd 1) hd hnear
  refine associated_invert_of_mapRingHom ?_
  exact ((hass.map (invert (R := ℚ))).trans key).trans hass.symm

/-- **The Alexander polynomial of a class is symmetric.**  A non-zero order of the Alexander
module of a class onto the integers, on a compact oriented 3-manifold whose boundary is empty or
a union of tori, is unchanged by `T ↦ T⁻¹` up to a unit. -/
theorem BoundaryTori.associated_invert_of_isOrder (o : Manifold.Orientation (𝓡∂ 3) M) {k : ℕ}
    (τ : BoundaryTori M k) {x₀ : M} (ψ : FundamentalGroup M x₀ →* Multiplicative ℤ)
    (hψ : Function.Surjective ψ) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module ψ hψ) Δ) (h0 : Δ ≠ 0) :
    Associated (invert Δ) Δ := by
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.isTopologicalManifold_of_forall_exists_chart fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  have := hM.pathConnectedSpace
  let W : TopologicalSpace.Opens M :=
    ⟨((𝓡∂ 3).boundary M)ᶜ, (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl⟩
  set ι : C(↥((𝓡∂ 3).boundary M)ᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the inclusion of the interior
  obtain ⟨e₀, he₀, hto⟩ := Manifold.exists_homotopyEquiv_interior (J := 𝓡∂ 3) (F := M)
  have hcompl : ((𝓡∂ 3).boundary M)ᶜ = (𝓡∂ 3).interior M := ModelWithCorners.compl_boundary
  let e' := (Homeomorph.setCongr hcompl).toHomotopyEquiv.trans e₀
  have he' : e'.toFun = ι := ContinuousMap.ext fun z => he₀ _
  obtain ⟨y, ⟨η₀⟩⟩ := hto x₀
  obtain ⟨w, η⟩ : ∃ w : ↥((𝓡∂ 3).boundary M)ᶜ, Nonempty (Path (w : M) x₀) :=
    ⟨⟨y, by rw [ModelWithCorners.compl_boundary]; exact y.2⟩, ⟨η₀.cast (he₀ y).symm rfl⟩⟩
  obtain ⟨η⟩ := η
  have hι : Function.Bijective (FundamentalGroup.map ι w) := by
    rw [← he']
    exact FundamentalGroup.map_bijective_of_homotopyEquiv e' w
  let ψ₁ := ψ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath η).toMonoidHom
  have hψ₁ : Function.Surjective ψ₁ :=
    hψ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath η).surjective
  have hΔ₁ := (Alexander.isOrder_congr ψ₁ hψ₁ ψ hψ
    (FundamentalGroup.fundamentalGroupMulEquivOfPath η) rfl Δ).2 hΔ
  -- the covering
  have : PathConnectedSpace ↥((𝓡∂ 3).boundary M)ᶜ := by
    have hW : ConnectedSpace ↥((𝓡∂ 3).boundary M)ᶜ := by
      rw [ModelWithCorners.compl_boundary]
      exact Manifold.connectedSpace_interior
    have : LocallyPathConnectedSpace ↥((𝓡∂ 3).boundary M)ᶜ :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) W
    exact pathConnectedSpace_iff_connectedSpace.2 hW
  have : LocallyPathConnectedSpace ↥((𝓡∂ 3).boundary M)ᶜ :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) W
  have hsemi : SemilocallySimplyConnected ↥((𝓡∂ 3).boundary M)ᶜ :=
    ChartedSpace.semilocallySimplyConnected_halfSpace 3 W
  obtain ⟨E, _, p, t, hp, ⟨e, rfl⟩, hsp, hE, hfib, hinf, hmon⟩ :=
    exists_isCoveringMap_zpow_monodromy_of_surjective hsemi
      (ψ₁.comp (FundamentalGroup.map ι w))⁻¹ (surjective_inv (hψ₁.comp hι.surjective))
  let _ := t.zpowAddAction
  have hq : IsAddQuotientCoveringMap p ℤ := hp.isAddQuotientCoveringMap_zpow hsp hfib hinf
  refine τ.associated_invert_of_covering o hq e hι ψ₁ hψ₁ (MonoidHom.ext fun g => ?_) hΔ₁ h0
  have h1 : Hurewicz.monodromyInt hq e g = ((ψ₁.comp (FundamentalGroup.map ι (p e)))⁻¹ g) :=
    (Hurewicz.monodromyInt_eq_iff hq e g _).2
      (hq.fundamentalGroupToMulOpposite_apply_eq_Iff.2 (hmon g).symm)
  rw [MonoidHom.inv_apply, h1, MonoidHom.inv_apply, inv_inv]

end Manifold3
