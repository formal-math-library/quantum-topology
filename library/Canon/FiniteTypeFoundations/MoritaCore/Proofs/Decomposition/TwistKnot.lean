import Canon.Casson.Morita.Proofs.Regluing.BandSign
import Canon.Casson.Morita.Proofs.Regluing.BicollarSmoothing
import Canon.FiniteTypeFoundations.MoritaCore.Proofs.Decomposition.TwistMappingClass
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.BoundaryEmbedding
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TwistBandFrame
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TwistModelPolynomial

/-!
# The knot of a separating twist

A positive twist about a separating curve of a surface of genus `g` with one boundary circle in
the boundary of the first piece of a genus `g` splitting of a simply connected manifold is, in a
frame `E` of positive intersection, a conjugate of a handle twist by `G`, and has a twist model
with coefficient one.  Half the second derivative of the Alexander polynomial of its knot is
`n / 4 - tr ((P S)²) / 2`, `P` the bivector of the first `n` handles carried by `G` and `S` the
symmetrised form `ω L`, `L` the projection to the classes killed by the second piece.

## Main results

* `FiniteTypeFoundations.exists_twistModel_handleTwist`: this model.
-/

open Set Topology Function Matrix FundamentalGroup LaurentPolynomial CategoryTheory
  AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

open MoritaCore Regluing BandTwist SeparatingFrame

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [SimplyConnectedSpace M]
  {oM : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M}
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ} {e : S → M}

/-- **The model of a positive separating twist**, with the frame in which it is a handle twist
and the second derivative of the Alexander polynomial of its knot. -/
theorem exists_twistModel_handleTwist (hS : Surface.IsOfType S g 1 0)
    (hH : Manifold3.IsHeegaardSplitting g H₁ H₂) (he : IsBoundaryOrientedEmbedding o oM H₁ e)
    (γ : C(Circle, S)) (hγi : Injective γ) (hγr : range γ = (𝓡∂ 2).boundary S)
    (E : FundamentalGroup S (γ 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hE : E (circleClass γ) = Surface.surfaceRelator g)
    (Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q) (i₀ : Fin g)
    (hk : Q (Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (γ 1)
          (Additive.ofMul (E.symm (FreeGroup.of (Sum.inl i₀)))))
        (Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (γ 1)
          (Additive.ofMul (E.symm (FreeGroup.of (Sum.inr i₀))))) = 1)
    (L : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (hL : omegaMatrix g * L + Lᵀ * omegaMatrix g = omegaMatrix g)
    (hchar : ∀ (A : Type) [AddCommGroup A] (χ : Vec g →+ A),
      (∃ s₁ : FundamentalGroup ↥H₁
          (pieceMap he.2.1 ((he.range_subset_surface hH).trans inter_subset_left) (γ 1)) →*
            Multiplicative A, ∀ x,
        s₁ (FundamentalGroup.map
          (pieceMap he.2.1 ((he.range_subset_surface hH).trans inter_subset_left)) (γ 1)
          (E.symm x)) = Multiplicative.ofAdd (χ (cl x - L *ᵥ cl x))) ∧
      ∃ s₂ : FundamentalGroup ↥H₂
          (pieceMap he.2.1 ((he.range_subset_surface hH).trans inter_subset_right) (γ 1)) →*
            Multiplicative A, ∀ x,
        s₂ (FundamentalGroup.map
          (pieceMap he.2.1 ((he.range_subset_surface hH).trans inter_subset_right)) (γ 1)
          (E.symm x)) = Multiplicative.ofAdd (χ (L *ᵥ cl x)))
    {C : Set S} {φ : Surface.Mod o (∅ : Set S)} (hφ : Surface.IsPositiveDehnTwist o ∅ C φ)
    (hC : ∃ x ∈ C, ¬ _root_.IsPreconnected (connectedComponent x \ C)) :
    ∃ (n m : ℕ) (hnm : n + m = g) (G : Surface.Johnson.wordStabilizer g)
      (f : Surface.diffeoGroup o (∅ : Set S)) (c : ↥(H₁ ∩ H₂) × ℝ → M) (B : Set ↥(H₁ ∩ H₂))
      (D : TwistModel oM H₁ H₂ (classExtend hH he.2.1 (he.range_subset_surface hH) f))
      (Δ : ℤ[T;T⁻¹]),
      (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = φ ∧
      (∀ (hf : (f : S ≃ₜ S) (γ 1) = γ 1) (x : FundamentalGroup S (γ 1)),
        E (mapOfEq ((f : S ≃ₜ S) : C(S, S)) hf x) =
          ((G * (hnm ▸ handleTwist n m) * G⁻¹ : Surface.Johnson.wordStabilizer g) :
            MoritaCore.Aut g) (E x)) ∧
      IsBicollar H₁ H₂ c ∧ D.IsSpanned c B ∧ D.q = 1 ∧
      Alexander.IsNormalizedAlexanderPolynomial ↥D.knot.complement Δ ∧
      ((eval₂ (RingHom.id ℤ) 1 (derivative (derivative Δ)) : ℤ) : ℚ) / 2 = (n : ℚ) / 4 -
        let W : Matrix (Fin g ⊕ Fin g) (Fin n ⊕ Fin n) ℚ :=
          ((classMatrix (G : MoritaCore.Aut g)).submatrix id
            (Sum.map (Fin.castLE (hnm ▸ Nat.le_add_right n m))
              (Fin.castLE (hnm ▸ Nat.le_add_right n m)))).map (Int.cast : ℤ → ℚ)
        let Θ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ :=
          (omegaMatrix g * L).map (Int.cast : ℤ → ℚ)
        (systemBivector W * symmetrization Θ * (systemBivector W * symmetrization Θ)).trace / 2
    := by
  obtain ⟨b, h, f, hb, hsm, hpres, -, hbd, hfb, hfo, hfφ⟩ :=
    exists_band_height_of_isPositiveDehnTwist o hS hφ hC
  have hbij := Surface.AnnulusExtension.bijective_mfderiv_of_preserves hpres
  have hγ0 : ∀ z, h (γ z) ≤ 1 / 6 := fun z =>
    (hbd _ (hγr ▸ mem_range_self z)).trans (by norm_num)
  let δA : C(Circle, {x | h x ≤ 1 / 6}) :=
    ⟨fun z => ⟨γ z, hγ0 z⟩, γ.continuous.subtype_mk _⟩
  have hδi : Injective δA := fun z w hzw => hγi (congrArg Subtype.val hzw)
  obtain ⟨n, m, e', ς, P, rfl, hB, heR, -, hς, hχ, hlast, hfirst, hfirst', htw⟩ :=
    exists_separating_frame_carried o hS hb hsm hbij hbd δA hδi fun z => hγr ▸ mem_range_self z
  obtain ⟨n', m', -, -, hA⟩ := exists_types_of_height o hS hb hsm hbij hbd
  have : PathConnectedSpace {x | h x ≤ 1 / 6} := hA.pathConnectedSpace
  have : PathConnectedSpace {x | 1 / 6 ≤ h x} := hB.pathConnectedSpace
  have : PathConnectedSpace S := hS.pathConnectedSpace
  have hς1 : (ς : ℤ) = 1 :=
    sign_eq_intersection o hS hb hsm hpres hbd δA hδi hγr E hE Q hQ i₀ hk ς P hς hχ
  let E' : FundamentalGroup S (γ 1) ≃* FreeGroup (Fin (n + m) ⊕ Fin (n + m)) := e'.symm
  have hE' : E' (circleClass γ) = Surface.surfaceRelator (n + m) :=
    (MulEquiv.symm_apply_eq e').2 heR.symm
  let G : Surface.Johnson.wordStabilizer (n + m) :=
    ⟨(E'.symm.trans E : MoritaCore.Aut (n + m)), by
      rw [MulAction.mem_stabilizer_iff, MulAut.smul_def, MulEquiv.trans_apply, ← hE',
        MulEquiv.symm_apply_apply]
      exact hE.trans hE'.symm⟩
  have hG : ∀ u, (G : MoritaCore.Aut (n + m)) u = E (E'.symm u) := fun _ => rfl
  -- the twist model
  have hb' : IsEmbedding (surfaceMap (he.range_subset_surface hH) ∘ b) :=
    (isClosedEmbedding_surfaceMap (he.range_subset_surface hH) he.2.1).isEmbedding.comp
      hb.isEmbedding
  obtain ⟨c₀, hc₀⟩ := exists_isBicollar (isTwoSidedSplitting hH)
  obtain ⟨c, hc, hsmooth⟩ := exists_isBicollar_smooth_band hc₀ hb'
  have hband := isTwistBand_classExtend (he.range_subset_surface hH) hH he.2.1 hb.isEmbedding
    (k := -1)
    (fun p => by rw [Units.val_neg, Units.val_one]; exact hfb p) hfo
  obtain ⟨D, -, hq, hspan⟩ := exists_twistModel_of_isBoundaryOrientedEmbedding he hc hband hsmooth
    hsm hpres fun _ => rfl
  -- the polynomial in the frame of the twist
  obtain ⟨L', hL', hchar', hV⟩ :=
    exists_projection_in_frame he.2.1 (he.range_subset_surface hH) G E E' hG hL hchar
  have : Nonempty ((𝓡∂ 2).boundary S) := ⟨⟨γ 1, hγr ▸ mem_range_self 1⟩⟩
  have hΔ := isNormalizedAlexanderPolynomial_knot_of_band hH hS he.2.1
    (he.range_subset_surface hH) γ hγi hγr E' hE'
    hb hbd (hγ0 1) ⟨b (1, coreHeight), (hb.apply_band (1, coreHeight)).ge⟩
    (P.map continuous_subtype_val) hlast hfirst hfirst' L' hL' hchar' D hc hspan
  obtain ⟨T, -, -, -, -, hpc⟩ := exists_classTransport_sides hb E' (x := γ 1) (hγ0 1)
    ⟨b (1, coreHeight), (hb.apply_band (1, coreHeight)).ge⟩ (P.map continuous_subtype_val)
    hlast hfirst hfirst'
  obtain ⟨hBo, hBc, -, hBd, hfr⟩ := upperPiece_spec hH he.2.1 (he.range_subset_surface hH)
    hb hbd hpc
  have hsp := hspan _ hBo hBc hBd hfr
  refine ⟨n, m, rfl, G, f, c, _, D, _, hfφ, fun hf x => ?_, hc, hsp, ?_, hΔ, ?_⟩
  · obtain ⟨w, rfl⟩ := e'.surjective x
    obtain ⟨h1, h2⟩ := htw (-1) ((f : S ≃ₜ S) : C(S, S)) hfb hfo hf
    rw [hς1, show -((1 : ℤ) * -1) = 1 by norm_num] at h1
    refine (congrArg E (apply_frame_eq_handleTwist _ e' 1 h1 h2 w)).trans ?_
    rw [zpow_one]
    have hw : E (e' w) = (G : MoritaCore.Aut (n + m)) w := rfl
    rw [hw]
    show (G : MoritaCore.Aut (n + m)) ((handleTwist n m : MoritaCore.Aut (n + m)) w) =
      (G : MoritaCore.Aut (n + m)) ((handleTwist n m : MoritaCore.Aut (n + m))
        ((G : MoritaCore.Aut (n + m)).symm ((G : MoritaCore.Aut (n + m)) w)))
    rw [MulEquiv.symm_apply_apply]
  · rw [hq, Units.val_neg, Units.val_one, neg_neg]
  · exact half_derivative_seifertDet _ _ _ 1 (seifertCorner_sub_transpose hL') hV

end FiniteTypeFoundations
