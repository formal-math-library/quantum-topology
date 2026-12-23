/-
The torsion of a closed three-manifold against those of the braid of a surgery presentation.
-/
import Canon.Bridge.Proofs.SeibergWitten.SurgeryPresentation
import Canon.Lemmas.CWComplex.TorsionModel.Specialisation
import Canon.Lemmas.SeibergWitten.TorsionSide.SurgeryMatch.Closed

/-!
# The torsions of a surgery presentation

Let `x / s` be a Milnor torsion of a closed connected oriented three-manifold `M`.  For every
non-zero class `c` outside the zero set of one element `d ≠ 0` of the group ring there is a
surgery presentation with positive values `a i` on the meridians and a braid `β` of the cable in
the twisted tube such that the equations of the torsions hold with `τM` the image of `x / s`
along `c`: the hypotheses `hA`, `hcable`, `hsurg` and `hτM` of
`SeibergWitten.TorsionSide.BraidExteriors.exists_mul_doubledSeries_eq_of_geometric_surgery`.

## Main results

* `SeibergWitten.TorsionSide.exists_surgeryPresentation_torsion`: the presentation.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Set Metric GroupRing SingularHomology Topology Topology.RelCWComplex Topology.CWComplex Knot
open LaurentPolynomial (T)

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  [ConnectedSpace M] [Topology.CWComplex (Set.univ : Set M)]
  [Topology.CWComplex.Finite (Set.univ : Set M)]

/-- **The torsions of a surgery presentation.** -/
theorem exists_surgeryPresentation_torsion (o : Manifold.Orientation (𝓡 3) M) {τ}
    (hτ : IsMilnorTorsion (X := M) τ)
    {s x : MonoidAlgebra ℤ (Multiplicative (integralH1 M ⧸ AddCommGroup.torsion (integralH1 M)))}
    (hx : τ * algebraMap _ (FractionRing _) s = algebraMap _ (FractionRing _) x) :
    ∃ d : MonoidAlgebra ℤ (Multiplicative (integralH1 M ⧸ AddCommGroup.torsion (integralH1 M))),
      d ≠ 0 ∧ ∀ c : (closedPiece o).H →+ ℤ, c ≠ 0 →
        Alexander.groupRingHom (AddMonoidHom.toMultiplicative c) d ≠ 0 →
        ∀ {K : Type} [Field K] (θ : ℤ[T;T⁻¹] →+* K), Function.Injective θ →
        ∃ (n : ℕ) (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) (R : Tube L)
          (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (μ : Fin (n + 1) → C(Circle, M))
          (a : Fin (n + 1) → ℕ),
          Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) R 0 1 o g ∧
          (∀ i (z : Circle), μ i z = g (R i (0, (z : ℂ)))) ∧ (∀ i, 1 ≤ a i) ∧
          (∀ i, c ((closedPiece o).classMap
            (integralH1.map (μ i) integralH1.circleGenerator)) = (a i : ℤ)) ∧
          (R.twist fun _ => 1).PreservesOrientation (Manifold.sphereOrientation 3) ∧
          (∀ i, ∑ j, L.linkingMatrix
            (fun l => ((R.twist fun _ => 1).corePair l).sphereLinkingNumber 0 1) i j * (a j : ℤ) =
              (a i : ℤ)) ∧
          ∃ (r : ℕ) (β : Braid.BraidGroup (r + 1)) (C : Braid.ClosureTube β) (τA τL τM : K),
            ((R.twist fun _ => 1).cableTube a).SameExterior C.tube ∧
            (∃ (ε : ℤˣ) (k : ℤ),
              τA * (θ (T 1) - 1) = ((ε : ℤ) : K) * θ (T k) * θ (Burau.alexander β)) ∧
            (∃ (ε : ℤˣ) (k : ℤ), τA = ((ε : ℤ) : K) * θ (T k) * θ (listDenominator
              (List.ofFn fun i => List.replicate (a i - 1) (a i : ℤ)).flatten) * τL) ∧
            (∃ (ε : ℤˣ) (k : ℤ), τM * θ (listDenominator
              (List.ofFn fun i => -c ((closedPiece o).classMap
                (integralH1.map (μ i) integralH1.circleGenerator)))) =
                ((ε : ℤ) : K) * θ (T k) * τL) ∧
            ∃ (ε : ℤˣ) (k : ℤ),
              τM * θ (Alexander.groupRingHom (AddMonoidHom.toMultiplicative c) s) =
                θ (((ε : ℤ) : ℤ[T;T⁻¹]) * T k *
                  Alexander.groupRingHom (AddMonoidHom.toMultiplicative c) x) := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨E, _, _, p, hp⟩ := SemilocallySimplyConnected.exists_isMaximalAbelianCovering
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 3)) M)
  have := hp.1.toMultiplicative.toContinuousConstSMul
  obtain ⟨d, hd, hall⟩ := hτ.exists_ne_zero_forall_isModelTorsion hp hx
  refine ⟨d, hd, fun c hc hcd => ?_⟩
  intro K _ θ hθ
  obtain ⟨n, L, R, g, μ, a, hg, hμ, ha, hca, hN, hl, -⟩ := exists_surgeryPresentation o hc
  have hxs : Kirby.IsSurgeryExterior ⟨L, fun i => (R.corePair i).sphereLinkingNumber 0 1⟩ R M o g :=
    hg.isSurgeryExterior fun _ => rfl
  obtain ⟨r, β, C, τA, τL, τM, hsame, hA, hcable, hsurg, hM⟩ :=
    exists_surgery_match hxs hp (c.comp (closedPiece o).classMap) μ hμ ha hca hN hl θ hθ
  refine ⟨n, L, R, g, μ, a, hg, hμ, ha, hca, hN, hl, r, β, C, τA, τL, τM, hsame, hA, hcable,
    hsurg, ?_⟩
  -- the torsion along `c` is the image of the fraction
  let c' : integralH1 M ⧸ AddCommGroup.torsion (integralH1 M) →+ ℤ := c
  let κ := Alexander.groupRingHom (AddMonoidHom.toMultiplicative c')
  obtain ⟨ε, h, τ', hτ', he⟩ := hall (θ.comp κ) fun h0 => hcd (hθ (h0.trans (map_zero θ).symm))
  erw [RingHom.comp_assoc, Alexander.groupRingHom_comp_mapDomainRingHom] at hτ'
  obtain ⟨v, hv⟩ := IsModelTorsion.exists_unit_eq _ θ hM hτ'
  obtain ⟨σ, k, hσ⟩ := exists_eq_sign_mul_T θ v
  refine ⟨ε * σ, k - c h.toAdd, ?_⟩
  simp only [RingHom.comp_apply, κ, Alexander.groupRingHom_of] at he
  have he' : ((ε : ℤ) : K) * θ (T (c h.toAdd)) * τ' *
      θ (Alexander.groupRingHom (AddMonoidHom.toMultiplicative c) s) =
      θ (Alexander.groupRingHom (AddMonoidHom.toMultiplicative c) x) := he
  rw [hv, hσ, sub_eq_add_neg, LaurentPolynomial.T_add, map_mul, map_mul, map_mul, map_intCast,
    ← he', Units.val_mul, Int.cast_mul]
  have hu : ((ε : ℤ) : K) * ((ε : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hh : θ (T (-c h.toAdd)) * θ (T (c h.toAdd)) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one]
  linear_combination (-((σ : ℤ) : K) * θ (T k) * τ' *
    θ (Alexander.groupRingHom (AddMonoidHom.toMultiplicative c) s)) *
      (((ε : ℤ) : K) * ((ε : ℤ) : K) * hh + hu)

end SeibergWitten.TorsionSide

end
