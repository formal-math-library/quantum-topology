/-
Coloured quantum invariants of links as specialised skein values of satellites: proof.
-/
import Canon.Homfly.Satellite.Statements
import Canon.Lemmas.Homfly.PlaneValue.Equiv
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.Homfly.Satellite.Assembly
import Canon.Lemmas.Homfly.Satellite.CoreValue

/-!
# Coloured `SU(N)` invariants as satellites: proof

* `Homfly.exists_framedHomfly_satellite_eq_linkValue_proved`.
-/

noncomputable section

namespace Homfly

open MvPolynomial Set QuantumGroup
open scoped Manifold

/-- A coefficient with a fraction regular at the substitution gives the specialised value. -/
theorem isSpecialisedFramedHomfly_of_mul_eq {F : Type*} [Field F]
    [Algebra (MvPolynomial (Fin 3) ℤ) F] [IsFractionRing (MvPolynomial (Fin 3) ℤ) F]
    {x v s : Fˣ} (hx : (x : F) = algebraMap (MvPolynomial (Fin 3) ℤ) F (X 0))
    (hv : (v : F) = algebraMap (MvPolynomial (Fin 3) ℤ) F (X 1))
    (hs : (s : F) = algebraMap (MvPolynomial (Fin 3) ℤ) F (X 2))
    (H : ClosedSkein (univ : Set ℂ) x v ((s : F) - ((s⁻¹ : Fˣ) : F)) ≃ₗ[F] F)
    (h1 : H (ClosedSkein.mk x v _ (ClosedLink.empty univ)) = 1) {N : ℕ}
    {a : ClosedSkein (univ : Set ℂ) x v ((s : F) - ((s⁻¹ : Fˣ) : F))}
    {p q : MvPolynomial (Fin 3) ℤ} {y : RatFunc ℚ}
    (hq : rankSubstitution N q ≠ 0)
    (h : H a * algebraMap (MvPolynomial (Fin 3) ℤ) F q = algebraMap (MvPolynomial (Fin 3) ℤ) F p)
    (hy : rankSubstitution N p / rankSubstitution N q = y) :
    IsSpecialisedFramedHomfly x v s N a y := by
  have hev : (aeval ![(x : F), v, s]).toRingHom = algebraMap (MvPolynomial (Fin 3) ℤ) F := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · exact RingHom.congr_fun (RingHom.ext_int ((aeval ![(x : F), v, s]).toRingHom.comp C)
        ((algebraMap (MvPolynomial (Fin 3) ℤ) F).comp C)) r
    · fin_cases i <;> simp [hx, hv, hs]
  refine ⟨?_, H a, p, q, hq, H.injective ?_, ?_, hy⟩
  · intro p p' hp
    refine IsFractionRing.injective (MvPolynomial (Fin 3) ℤ) F ?_
    rwa [← hev]
  · rw [map_smul, h1, smul_eq_mul, mul_one]
  · simpa [← hev] using h

/-- The invariant of `SU(N)` coloured by `V_λ` is the specialised framed Homfly polynomial of the
satellite by `Q_λ`.

Route: both results on which the source builds are proved for closed braids.  For the vector module
(its Theorem 6.1) the quantum trace of a braid is the framed Homfly value
(`QuantumInvariant.skeinTrace_eq_trace_vector`); and the idempotent of `λ` projects the tensor power
of the vector module onto one copy of `V_λ` (its Proposition 6.2,
`QuantumInvariant.exists_idempotentModule`).  So the state sum of a closed braid is a trace of the
cabled braid with the idempotents in the cables
(`QuantumInvariant.braidValue_eq_skeinTrace_aistonMorton`), and the satellite has the same trace as
its value in the plane (`Homfly.apply_satellite_eq_skeinTrace`).  The two are compared in the local
ring of the substitution, where all coefficients lie (`Homfly.exists_map_eq_satellite`).  The framed
Homfly polynomial is the linear form `Homfly.planeValue`, which is an equivalence by
`Homfly.exists_planeEquiv_of_linearMap`; a primitive idempotent of the block has the closure of the
normalised quasi-idempotent by `Homfly.map_eq_of_primitive_of_mem_span`; the invariant exists by
`QuantumInvariant.exists_isLinkValue` and tubular neighbourhoods by `Homfly.exists_isTubularFamily`.
Departures: Jimbo's theorem, that the braids span the centraliser of the quantum group on a tensor
power, is not used; in its place the character of the image of the idempotent is a Schur polynomial
(`QuantumInvariant.vectorWeightTrace_matUnit`).  State sums are taken on closed braids only, not on
tangles. -/
theorem exists_framedHomfly_satellite_eq_linkValue_proved (F : Type*) [Field F]
    [Algebra (MvPolynomial (Fin 3) ℤ) F] [IsFractionRing (MvPolynomial (Fin 3) ℤ) F]
    (x v s : Fˣ) (hx : (x : F) = algebraMap (MvPolynomial (Fin 3) ℤ) F (X 0))
    (hv : (v : F) = algebraMap (MvPolynomial (Fin 3) ℤ) F (X 1))
    (hs : (s : F) = algebraMap (MvPolynomial (Fin 3) ℤ) F (X 2))
    (N : ℕ) (hN : 2 ≤ N) (C : CartanDatum (Fin (N - 1))) (hC : C.cartan = CartanMatrix.A (N - 1))
    (hd : ∀ i, C.d i = 1) :
    let t : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    ∃ H : ClosedSkein (univ : Set ℂ) x v ((s : F) - ((s⁻¹ : Fˣ) : F)) →ₗ[F] F,
      IsFramedHomflyPolynomial x v _ H ∧
      (∀ L : ClosedLink univ, H (ClosedSkein.mk x v _ L) ∈ Subring.closure
        ({(x : F), ↑x⁻¹, (v : F), ↑v⁻¹, (s : F), ↑s⁻¹, ((s : F) - ((s⁻¹ : Fˣ) : F))⁻¹} : Set F)) ∧
      (∀ (U : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
        (E : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (hE : IsTubularFamily U E), U.toLink = Knot.unknot → (∀ t, U.framing 0 t = !₂[0, 0, 1]) →
          H (ClosedSkein.pushMap hE.isEmbeddingFamily x v _ fun _ =>
              Annulus.braidClosure x v _ (1 : Braid.BraidGroup 1)) =
            ((↑v⁻¹ : F) - v) / ((s : F) - ((s⁻¹ : Fˣ) : F))) ∧
      (∀ μ : YoungDiagram, aistonMortonElement x s μ ≠ 0 ∧
        (∃ (α : F) (y : RatFunc ℚ), y ≠ 0 ∧
          IsSpecialisedFramedHomfly x v s N
            (α • ClosedSkein.mk x v _ (ClosedLink.empty univ)) y ∧
          aistonMortonElement x s μ * aistonMortonElement x s μ =
            α • aistonMortonElement x s μ) ∧
        ∀ (α : F) (u : SkeinAlgebra F (↑x⁻¹ : F) ((s : F) - ((s⁻¹ : Fˣ) : F)) μ.cells.card),
          aistonMortonElement x s μ * aistonMortonElement x s μ =
              α • aistonMortonElement x s μ →
            IsPrimitiveIdempotentElem u →
            u ∈ youngBlock x s μ →
              Annulus.closure x v _ μ.cells.card u =
                Annulus.closure x v _ μ.cells.card (α⁻¹ • aistonMortonElement x s μ)) ∧
      ∀ (k : ℕ) (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k),
        (∃ E, IsTubularFamily L E) ∧
        (∃ f : Fin k → ℤ, ∀ (i : Fin k) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1),
          K.toFun 0 = L.toFun i → K.framing 0 = L.framing i → K.IsSelfLinkingNumber (f i)) ∧
        ∀ f : Fin k → ℤ,
          (∀ (i : Fin k) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1),
            K.toFun 0 = L.toFun i → K.framing 0 = L.framing i → K.IsSelfLinkingNumber (f i)) →
          (∀ (E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
            (hE : IsTubularFamily L E) (y : RatFunc ℚ),
            QuantumInvariant.IsLinkValue C t ⟨L.toLink.toSphere, f⟩
                (fun _ j => if (j : ℕ) = 0 then 1 else 0) y →
              IsSpecialisedFramedHomfly x v s N
                (ClosedSkein.pushMap hE.isEmbeddingFamily x v _ fun _ =>
                  Annulus.braidClosure x v _ (1 : Braid.BraidGroup 1)) y) ∧
          ∀ lam : Fin k → YoungDiagram, (∀ i, (lam i).colLen 0 ≤ N) →
            (∃ y, QuantumInvariant.IsLinkValue C t ⟨L.toLink.toSphere, f⟩
              (fun i j => ((lam i).rowLen j : ℤ) - (lam i).rowLen ((j : ℕ) + 1)) y) ∧
            ∀ y, QuantumInvariant.IsLinkValue C t ⟨L.toLink.toSphere, f⟩
                (fun i j => ((lam i).rowLen j : ℤ) - (lam i).rowLen ((j : ℕ) + 1)) y →
              ∀ (E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
                (hE : IsTubularFamily L E) (α : Fin k → F),
                (∀ i, α i ≠ 0 ∧
                  aistonMortonElement x s (lam i) * aistonMortonElement x s (lam i) =
                    α i • aistonMortonElement x s (lam i)) →
                IsSpecialisedFramedHomfly x v s N
                  (ClosedSkein.pushMap hE.isEmbeddingFamily x v _ fun i =>
                    Annulus.closure x v _ (lam i).cells.card
                      ((α i)⁻¹ • aistonMortonElement x s (lam i))) y := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain rfl : C = CartanDatum.typeA (n + 1 - 1) := by
    cases C
    simp only at hC hd
    obtain rfl := hC
    obtain rfl := funext hd
    rfl
  obtain ⟨H, h1, h2, h3, h4⟩ := exists_satellite_eq_linkValue_typeA x v s hx hv hs n fun hz =>
    exists_planeEquiv_of_linearMap x v hz (inv_mul_cancel₀ hz.ne_zero) (planeValue x v hz)
      (planeValue_mk x v hz)
  let τ : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  have hsub : (aeval ![(↑τ⁻¹ : RatFunc ℚ), ↑(τ ^ ((n + 1) * (n + 1)))⁻¹, ↑(τ ^ (n + 1))] :
      MvPolynomial (Fin 3) ℤ →ₐ[ℤ] RatFunc ℚ) = rankSubstitution (n + 1) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [rankSubstitution, τ]
  refine ⟨H.toLinearMap, ⟨h1, fun a => H.injective (by simp [h1])⟩, h2, fun U E hE hU hfr => ?_,
    fun μ => ⟨(h3 μ).1, ?_, fun α u hα hu =>
    (h3 μ).2.2 α u hα hu.ne_zero hu.isIdempotentElem hu.eq_zero_or_eq_zero⟩, fun k L =>
    ⟨(h4 k L).1, ?_, fun f hf => ⟨fun E hE y hy => ?_, fun lam hlam =>
      ⟨((h4 k L).2 f hf lam hlam).1, fun y hy E hE α hα => ?_⟩⟩⟩⟩
  · -- the trivial circle
    have hz : (s : F) - ((s⁻¹ : Fˣ) : F) ≠ 0 := fun h => by
      have h2 : (s : F) * s = 1 := by
        rw [sub_eq_zero] at h
        nth_rw 1 [h]
        exact Units.inv_mul s
      rw [hs, ← map_mul, ← (algebraMap (MvPolynomial (Fin 3) ℤ) F).map_one] at h2
      have := congrArg (eval fun _ => (0 : ℤ))
        (IsFractionRing.injective (MvPolynomial (Fin 3) ℤ) F h2)
      simp at this
    let O : ClosedLink univ := ⟨PlaneCircle.circle, PlaneCircle.isSurfaceTangle_circle⟩
    have hO : O.1.points = ⋃ i, framedPointsOn (U.toFun i) (U.framing i) univ := by
      refine PlaneCircle.points_circle.trans (Set.ext fun q => ?_)
      rw [mem_iUnion, Fin.exists_fin_one,
        show U.toFun 0 = Knot.unknot 0 from congrArg (fun K => K.toFun 0) hU,
        show U.framing 0 = fun _ => vertical from funext hfr]
    rw [pushMap_core_eq_mk x v _ hE O hO]
    have h := congrArg H (z_smul_mk_eq_of_points_eq x v ((s : F) - ((s⁻¹ : Fˣ) : F)) O
      PlaneCircle.points_circle)
    rw [map_smul, map_smul, h1, smul_eq_mul, smul_eq_mul, mul_one] at h
    rw [LinearEquiv.coe_coe, eq_div_iff hz, mul_comm, h]
  · -- the scalar of the quasi-idempotent
    obtain ⟨p, q, hp, hq, he⟩ := (h3 μ).2.1
    rw [hsub] at hp hq
    refine ⟨_, rankSubstitution (n + 1) p / rankSubstitution (n + 1) q, div_ne_zero hp hq,
      isSpecialisedFramedHomfly_of_mul_eq hx hv hs H h1 (p := p) hq ?_ rfl, he⟩
    rw [map_smul, h1, smul_eq_mul, mul_one, div_mul_cancel₀]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 3) ℤ) F)).2
      fun h => hq (by rw [h, map_zero])
  · -- the self-linking numbers
    obtain ⟨z, ε₀, hε₀, hz⟩ := L.exists_int_forall_linkingIntegral_pushoff
    refine ⟨z, fun i K hK hKf => ?_⟩
    have hpush : ∀ ε, K.pushoff 0 ε = L.pushoff i ε := fun ε => by
      funext t; simp [Knot.FramedLink.pushoff, hK, hKf]
    exact K.exists_pos_forall_link_pushoff 0 hε₀ fun ε h0 hle => by
      rw [hpush, hK]; exact (hz ε h0 hle i).1
  · -- the vector module on every component: satellites by core circles
    obtain ⟨μ, hlen, hcard, hrow⟩ := exists_singleCell
    have hwt : (fun (_ : Fin k) (j : Fin n) =>
        ((μ.rowLen j : ℕ) : ℤ) - μ.rowLen ((j : ℕ) + 1)) =
          fun (_ : Fin k) (j : Fin n) => if (j : ℕ) = 0 then (1 : ℤ) else 0 := by
      funext i j
      rw [hrow, hrow, if_neg (Nat.succ_ne_zero _)]
      split_ifs <;> simp
    have hone := aistonMortonElement_of_card_eq_one x s μ hcard
    obtain ⟨p, q, hq, hv', hy'⟩ := ((h4 k L).2 f hf (fun _ => μ) fun _ => by rw [hlen]; omega).2 y
      (by rw [hwt]; exact hy) E hE (fun _ => 1)
      fun _ => ⟨one_ne_zero, by rw [hone, one_mul, one_smul]⟩
    rw [hsub] at hq hy'
    refine isSpecialisedFramedHomfly_of_mul_eq hx hv hs H h1 hq ?_ hy'
    simpa only [inv_one, one_smul,
      Annulus.closure_aistonMortonElement_of_card_eq_one x v s μ hcard] using hv'
  · -- coloured components
    obtain ⟨p, q, hq, hv', hy'⟩ := ((h4 k L).2 f hf lam hlam).2 y hy E hE α hα
    rw [hsub] at hq hy'
    exact isSpecialisedFramedHomfly_of_mul_eq hx hv hs H h1 hq hv' hy'

end Homfly
