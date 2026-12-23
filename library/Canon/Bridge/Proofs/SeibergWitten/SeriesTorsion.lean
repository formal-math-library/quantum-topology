/-
The series of a closed three-manifold against its Milnor torsion, from bands to closed braids.
-/
import Canon.Bridge.Proofs.SeibergWitten.SurgeryMatch
import Canon.Lemmas.GroupRing.ConeSeries.NonVanishing
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSurgeryValue

/-!
# The series of a closed manifold against its torsion

Let a centred valuation have the exteriors of closed braids, and let centred bands lead from the
complement of every presented link to the exterior of every closed braid with the exterior of its
cable.  Then along every non-zero class outside the zero set of one element of the group ring
the series of the valuation times `s` is, read in `T` and up to a signed power of it, `x`, where
`x / s` is a Milnor torsion: the classes form an open cone, not empty.

## Main results

* `Alexander.groupRingHom_eq_mapDomain`: the image along a class as a push of coefficients.
* `SeibergWitten.TorsionSide.BraidExteriors.exists_forall_mul_doubledSeries_eq_of_bands`: the
  equation.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Set Metric GroupRing SingularHomology Topology Topology.CWComplex Knot
open LaurentPolynomial (T)

noncomputable section

namespace Alexander

/-- The image along a class is the push of the coefficients. -/
theorem groupRingHom_eq_mapDomain {L : Type*} [AddCommGroup L] (φ : L →+ ℤ)
    (y : MonoidAlgebra ℤ (Multiplicative L)) :
    groupRingHom (AddMonoidHom.toMultiplicative φ) y =
      AddMonoidAlgebra.mapDomain φ ((AddMonoidAlgebra.toMultiplicative ℤ L).symm y) := by
  obtain ⟨z, rfl⟩ := (AddMonoidAlgebra.toMultiplicative ℤ L).surjective y
  rw [RingEquiv.symm_apply_apply]
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add z w hz hw => simp [map_add, hz, hw, AddMonoidAlgebra.mapDomain_add]
  | single a r =>
    simp [groupRingHom, tpow, AddMonoidAlgebra.toMultiplicative, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.of_apply]

end Alexander

namespace SeibergWitten.TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  [ConnectedSpace M] [Topology.CWComplex (Set.univ : Set M)]
  [Topology.CWComplex.Finite (Set.univ : Set M)]

/-- **The series against the torsion, class by class**, from centred bands to closed braids. -/
theorem BraidExteriors.exists_forall_mul_doubledSeries_eq_of_bands {K : Comparison}
    (hK : K.Restricts) {J : Valuation (geometricSystem K)} (B : BraidExteriors J)
    {Z : Centring (geometricSystem K)}
    (hc : ∀ x, B.centre x = Z.centre (B.piece x) (B.cls x)) {b₁ : ℤ} {ε : ℤˣ}
    (hsolid : seriesAction (AddMonoidAlgebra.single 1 1 - 1)
        (J.valueAlong (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩)) =
      ⇑(AddMonoidAlgebra.single b₁ (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff)
    (hcentre : Z.centre (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩) + 2 * b₁ = 1)
    (o : Manifold.Orientation (𝓡 3) M) (b : K.Base (closedPiece o))
    (hband : ∀ (n : ℕ) (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      (R : Tube L) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (μ : Fin (n + 1) → C(Circle, M)) (a : Fin (n + 1) → ℕ)
      (c : (closedPiece o).H →+ ℤ),
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) R 0 1 o g →
      (∀ i (z : Circle), μ i z = g (R i (0, (z : ℂ)))) → (∀ i, 1 ≤ a i) →
      (∀ i, c ((closedPiece o).classMap
        (integralH1.map (μ i) integralH1.circleGenerator)) = (a i : ℤ)) →
      (R.twist fun _ => 1).PreservesOrientation (Manifold.sphereOrientation 3) →
      (∀ i, ∑ j, L.linkingMatrix
        (fun l => ((R.twist fun _ => 1).corePair l).sphereLinkingNumber 0 1) i j * (a j : ℤ) =
          (a i : ℤ)) →
      ∀ (r : ℕ) (β : Braid.BraidGroup (r + 1)) (C : Braid.ClosureTube β),
      ((R.twist fun _ => 1).cableTube a).SameExterior C.tube →
      ∀ (φ : Fin (n + 1) → TorusDiffeomorph), (∀ i x y, φ i (x * y) = φ i x * φ i y) →
      ∀ (i₀ : C(((linkPiece R (Manifold.sphereOrientation 3)).reparam φ).carrier, M)),
      (∀ y, i₀ y = g y.1) →
      ∀ b₀ : K.Base ((linkPiece R (Manifold.sphereOrientation 3)).reparam φ),
        ∃ (N : (geometricSystem K).Piece) (cN : (geometricSystem K).H N →+ ℤ)
          (q : CablePath J (K.piece ((linkPiece R (Manifold.sphereOrientation 3)).reparam φ) b₀)
            (c.comp (TorusManifold.mapH i₀)) N cN
              (List.ofFn fun i => List.replicate (a i - 1) (a i : ℤ)).flatten),
          q.IsCentred Z ∧ ∃ ν : ℤˣ, Z.value J (B.piece ⟨r + 1, β⟩) (B.cls ⟨r + 1, β⟩) =
            HahnSeries.single 0 (ν : ℤ) * Z.value J N cN)
    {τ} (hτ : IsMilnorTorsion (X := M) τ)
    {s x : MonoidAlgebra ℤ (Multiplicative (integralH1 M ⧸ AddCommGroup.torsion (integralH1 M)))}
    (hx : τ * algebraMap _ (FractionRing _) s = algebraMap _ (FractionRing _) x) :
    ∃ d : MonoidAlgebra ℤ (Multiplicative (integralH1 M ⧸ AddCommGroup.torsion (integralH1 M))),
      d ≠ 0 ∧ ∀ c : (closedPiece o).H →+ ℤ, c ≠ 0 →
        Alexander.groupRingHom (AddMonoidHom.toMultiplicative c) d ≠ 0 →
        (closedPiece o).IsAdmissible c ∧ ∃ P : LaurentSeries ℤ, P ≠ 0 ∧ ∃ (k : ℤ) (σ : ℤˣ),
          P * (doubleHom (Alexander.groupRingHom (AddMonoidHom.toMultiplicative c) s) *
              doubledSeries (J.valueAlong (K.piece (closedPiece o) b) c)) =
            HahnSeries.single k (σ : ℤ) *
              (P * doubleHom (Alexander.groupRingHom (AddMonoidHom.toMultiplicative c) x)) := by
  obtain ⟨d, hd, hall⟩ := exists_surgeryPresentation_torsion o hτ hx
  refine ⟨d, hd, fun c hc₀ hcd => ?_⟩
  obtain ⟨n, L, R, g, μ, a, hg, hμ, ha, hca, hN, hl, r, β, C, τA, τL, τM, hsame, hA, hcable,
      hsurg, δ, e, hM⟩ :=
    hall c hc₀ hcd (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))
      (IsFractionRing.injective ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hcμ : ∀ i, c ((closedPiece o).classMap
      (integralH1.map (μ i) integralH1.circleGenerator)) ≠ 0 := fun i => by
    rw [hca]
    exact_mod_cast Nat.one_le_iff_ne_zero.1 (ha i)
  have hcable₀ : ∀ l ∈ (List.ofFn fun i => List.replicate (a i - 1) (a i : ℤ)).flatten,
      l ≠ 0 := by
    simp only [List.mem_flatten, List.mem_ofFn]
    rintro l ⟨_, ⟨i, rfl⟩, hl⟩
    rw [List.eq_of_mem_replicate hl]
    exact_mod_cast Nat.one_le_iff_ne_zero.1 (ha i)
  obtain ⟨hadm, P, hP, k, σ, h⟩ := B.exists_mul_doubledSeries_eq_of_geometric_surgery hK β (hc _)
    (hc _) hsolid hcentre hg b μ hμ c hcμ hcable₀
    (hband n L R g μ a c hg hμ ha hca hN hl r β C hsame) _
    (IsFractionRing.injective ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) hA hcable hsurg hM
  refine ⟨hadm, P, hP, k + 2 * e, σ * δ, h.trans ?_⟩
  rw [map_mul doubleHom, map_mul doubleHom, map_intCast, LaurentPolynomial.T, doubleHom_single,
    ← HahnSeries.single_zero_intCast]
  have key : HahnSeries.single k (σ : ℤ) *
      (HahnSeries.single 0 (δ : ℤ) * HahnSeries.single (2 * e) 1) =
        (HahnSeries.single (k + 2 * e) ((σ * δ : ℤˣ) : ℤ) : LaurentSeries ℤ) := by
    simp [HahnSeries.single_mul_single, Units.val_mul]
  linear_combination (P * doubleHom (Alexander.groupRingHom
    (AddMonoidHom.toMultiplicative c) x)) * key

end SeibergWitten.TorsionSide

end
