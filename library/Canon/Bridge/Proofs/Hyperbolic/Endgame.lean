import Canon.Bridge.Proofs.Hyperbolic.Endgame.TruncationHaken
import Canon.Bridge.Proofs.Hyperbolic.Truncation
import Canon.Bridge.Proofs.Manifold.Peripheral
import Canon.Hyperbolic.FiniteVolume
import Canon.Lemmas.Hyperbolic.Endgame.Representation
import Canon.Lemmas.Hyperbolic.FiniteOrder
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional.Piece
import Canon.Manifold3.Waldhausen.Proofs.Existence
import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace.Interior

/-!
# A discrete faithful representation hyperbolises

Let `M` be as in the hyperbolisation theorem and let its group have a discrete faithful
orientation-preserving representation in the isometries of hyperbolic 3-space, acting freely.
The orbit space has one cusp for each boundary torus and a horoball truncation of it is a Haken
manifold with the group and the peripheral structure of `M`, so it is `M` by Waldhausen's
theorem.

Route: cusps from the degree of an equivariant map; Waldhausen's rigidity for the truncation.

## Main results

* `Manifold3.isHaken_of_hasToroidalBoundary`: `M` is Haken.
* `Manifold3.carriesFiniteVolumeStructure_of_representation`: the endgame, for peripheral
  subgroups nested only trivially.
-/

noncomputable section

open Set Function Topology
open scoped MatrixGroups unitInterval Manifold ContDiff

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M]

/-- A manifold as in the hyperbolisation theorem is Haken. -/
theorem isHaken_of_hasToroidalBoundary (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : IsIrreducible M) (htori : HasToroidalBoundary M)
    (hne : (TopManifold.boundary 3 M).Nonempty)
    (hinj : IsPi1Injective (TopManifold.boundary 3 M)) : Canon.IsHaken M := by
  have hX := isToralPiece_of_hasToroidalBoundary hor hirr htori hne hinj
  refine ⟨inferInstance, inferInstance, hX.isOrientableManifold, hX.isIrreducible,
    Canon.isSufficientlyLarge_of_isPi1Injective_boundary hX.isOrientableManifold
      hX.boundary_nonempty (fun a ha => ⟨fun χ => ?_⟩) hX.isPi1Injective⟩
  obtain ⟨t⟩ := hX.nonempty_torus a ha
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Canon.simplyConnectedSpace_sphere (E := EuclideanSpace ℝ (Fin 3)) (by simp)
  have : SimplyConnectedSpace (Circle × Circle) :=
    (t.symm.trans χ).toHomotopyEquiv.simplyConnectedSpace
  have := (FundamentalGroup.torusEquiv 1 1).toEquiv.nontrivial
  exact false_of_nontrivial_of_subsingleton (FundamentalGroup (Circle × Circle) (1, 1))

/-- **The endgame of hyperbolisation.** A discrete faithful representation of the group hyperbolises
a manifold as in the hyperbolisation theorem whose peripheral subgroups are nested only
trivially. -/
theorem carriesFiniteVolumeStructure_of_representation (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : IsIrreducible M) (htori : HasToroidalBoundary M)
    (hne : (TopManifold.boundary 3 M).Nonempty)
    (hinj : IsPi1Injective (TopManifold.boundary 3 M)) (x : M)
    (hperiph : ∀ H : Subgroup (FundamentalGroup M x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M x, ∃ K ∈ C, H ≤ K)
    (hsep : ∀ (a c : TopManifold.boundary 3 M) (γ : Path (a : M) x) (γ' : Path (c : M) x),
      FundamentalGroup.peripheralSubgroupB _ a γ ≤ FundamentalGroup.peripheralSubgroupB _ c γ' →
        c ∈ connectedComponent a ∧ FundamentalGroup.peripheralSubgroupB _ a γ =
          FundamentalGroup.peripheralSubgroupB _ c γ')
    (ρ : FundamentalGroup M x →* Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (hρ : Injective ρ) (hρo : ρ.range ≤ Hyperbolic.orientationPreserving)
    (hpd : ∀ (c : Hyperbolic.UpperHalfSpace) (r : ℝ),
      {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace | g ∈ ρ.range ∧
        (g '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite)
    (hfree : ∀ g ∈ ρ.range, ∀ q : Hyperbolic.UpperHalfSpace, g q = q → g = 1) :
    Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M)ᶜ := by
  have hH := isHaken_of_hasToroidalBoundary hor hirr htori hne hinj
  have hM : TopManifold.IsTopologicalManifold 3 M := .ofOther hH.isOrientable.1
  obtain ⟨n, S, m, l, g, a, b, hn, hSΓ, hc, htori₁, htori₂⟩ :=
    Hyperbolic.exists_isCuspCoordinates_of_representation hM htori hne hinj x hperiph hsep ρ hρ
      hρo hpd hfree
  obtain ⟨M₀, e, H, hEm, hEl, -⟩ :=
    hc.exists_isHoroballTruncationBy (fun _ => 2) fun _ => one_lt_two
  -- the truncation is Haken
  have hΓ : ∀ γ : Hyperbolic.otherGroup S.Γ, ∃ A : SL(2, ℂ),
      ∀ p : Canon.UpperHalfSpace3, γ • p = A • p := fun γ => by
    obtain ⟨γ, rfl⟩ := (Hyperbolic.otherGroupEquiv S.Γ).surjective γ
    obtain ⟨A, hA⟩ := hρo (hSΓ.le γ.2)
    refine ⟨A, fun p => ?_⟩
    obtain ⟨p, rfl⟩ := Hyperbolic.UpperHalfSpace.toOther.surjective p
    rw [Hyperbolic.otherGroupEquiv_smul, ← Hyperbolic.UpperHalfSpace.toOther_smul, ← hA]
    rfl
  have hN := H.isHaken ⟨0, hn⟩ hΓ S S.otherHomeomorph
  have hN₀ : TopManifold.IsTopologicalManifold 3 M₀ := .ofOther hN.isOrientable.1
  obtain ⟨hinjN, y, ψ, hψ₁, hψ₂⟩ := H.exists_peripheralMulEquiv
  -- the group of the manifold, carried to the group of the orbit space
  let θ₀ : FundamentalGroup M x ≃* S.Γ :=
    (MonoidHom.ofInjective hρ).trans (MulEquiv.subgroupCongr hSΓ.symm)
  let θ : FundamentalGroup M x ≃* Hyperbolic.otherGroup S.Γ :=
    θ₀.trans (Hyperbolic.otherGroupEquiv S.Γ)
  have hθ : ∀ (i : Fin n) (c : TopManifold.boundary 3 M) (γ : Path (c : M) x),
      (FundamentalGroup.peripheralSubgroupB _ c γ).map ρ =
          Subgroup.closure {(m i).1, (l i).1} →
        (FundamentalGroup.peripheralSubgroupB _ c γ).map θ.toMonoidHom =
          Subgroup.closure {H.translation i 0 1, H.translation i 1 0} := fun i c γ h => by
    have h₀ : (FundamentalGroup.peripheralSubgroupB _ c γ).map θ₀.toMonoidHom =
        Subgroup.closure {m i, l i} := by
      refine Subgroup.map_injective S.Γ.subtype_injective ?_
      rw [Subgroup.map_map, MonoidHom.map_closure, image_pair]
      exact h
    rw [show θ.toMonoidHom = (Hyperbolic.otherGroupEquiv S.Γ).toMonoidHom.comp θ₀.toMonoidHom
      from rfl, ← Subgroup.map_map, h₀, MonoidHom.map_closure, image_pair]
    exact congrArg₂ (fun u v => Subgroup.closure {u, v}) (hEm i) (hEl i)
  let φ : FundamentalGroup M₀ y ≃* FundamentalGroup M x := ψ.trans θ.symm
  have hφ₀ : ∀ (i : Fin n) (c : TopManifold.boundary 3 M₀) (γ : Path (c : M₀) y)
      (δ : Hyperbolic.otherGroup S.Γ) (d : TopManifold.boundary 3 M) (γ' : Path (d : M) x),
      (FundamentalGroup.peripheralSubgroupB _ c γ).map ψ.toMonoidHom =
          (Subgroup.closure {H.translation i 0 1, H.translation i 1 0}).map
            (MulAut.conj δ).toMonoidHom →
      (FundamentalGroup.peripheralSubgroupB _ d γ').map ρ =
          Subgroup.closure {(m i).1, (l i).1} →
      ∃ γ'' : Path (d : M) x, (FundamentalGroup.peripheralSubgroupB _ c γ).map φ.toMonoidHom =
        FundamentalGroup.peripheralSubgroupB _ d γ'' := fun i c γ δ d γ' h₁ h₂ => by
    obtain ⟨γ'', h⟩ := FundamentalGroup.exists_path_peripheralSubgroup_eq_map_conj _ d γ'
      (θ.symm δ)
    refine ⟨γ'', Subgroup.map_injective (f := θ.toMonoidHom) θ.injective ?_⟩
    rw [h, Subgroup.map_map, Subgroup.map_map, show θ.toMonoidHom.comp φ.toMonoidHom =
      ψ.toMonoidHom from MonoidHom.ext fun z => θ.apply_symm_apply (ψ z), h₁, ← hθ i d γ' h₂,
      Subgroup.map_map]
    exact congrArg (Subgroup.map · (FundamentalGroup.peripheralSubgroupB _ d γ'))
      (MonoidHom.ext fun z => show δ * θ z * δ⁻¹ = θ (θ.symm δ * z * (θ.symm δ)⁻¹) by
        rw [map_mul, map_mul, map_inv, θ.apply_symm_apply])
  have hφ : Canon.PreservesPeripheralStructure φ := by
    rw [Canon.preservesPeripheralStructure_iff hM hN₀ φ]
    refine FundamentalGroup.image_peripheralClassesB_eq φ (fun c => ?_) fun d => ?_
    · obtain ⟨i, γ, δ, h₁⟩ := hψ₁ c
      obtain ⟨d, γ', h₂⟩ := htori₁ i
      obtain ⟨γ'', h⟩ := hφ₀ i c γ δ d γ' h₁ h₂
      exact ⟨γ, d, γ'', h⟩
    · obtain ⟨i, γ', h₂⟩ := htori₂ d
      obtain ⟨c, γ, δ, h₁⟩ := hψ₂ i
      obtain ⟨γ'', h⟩ := hφ₀ i c γ δ d γ' h₁ h₂
      exact ⟨γ'', c, γ, h⟩
  -- Waldhausen
  obtain ⟨h, -⟩ := Canon.exists_homeomorph_inducing_of_isHaken_all hH hN
    (hM.boundary_eq_other ▸ hinj) (hN₀.boundary_eq_other ▸ hinjN) φ hφ
  obtain ⟨χ, -⟩ := H.exists_interior_homeomorph
  refine ⟨S.transport ((Homeomorph.setCongr hM.compl_boundary_eq_other).trans
    ((Canon.manifoldInteriorHomeomorph 3 h.symm).trans (χ.trans S.otherHomeomorph.symm))),
    ?_, ?_, ?_, ?_⟩
  · rw [Hyperbolic.CompleteStructure.transport_Γ, hSΓ]
    exact hρo
  · rw [Hyperbolic.CompleteStructure.transport_Γ, hSΓ]
    exact (Hyperbolic.discreteTopology_comap_moebius_iff hρo).2 hpd
  · intro q hq
    rw [Hyperbolic.CompleteStructure.transport_Γ, hSΓ] at hq
    exact Hyperbolic.eq_one_of_isOfFinOrder_of_forall_fixed_eq_one hρo hfree hq
  · rw [Hyperbolic.CompleteStructure.transport_volume]
    obtain ⟨K, hK, hcov⟩ := hc.exists_cover
    exact S.volume_lt_top_of_cusps g a b m l hc.linearIndependent hc.shift_meridian
      hc.shift_longitude hK hcov

end Manifold3

end
