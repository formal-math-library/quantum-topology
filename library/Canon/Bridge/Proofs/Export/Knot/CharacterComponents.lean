import Canon.Bridge.Proofs.Hyperbolic.KnotClasses
import Canon.Bridge.Proofs.Knot.TwoBridgeRational
import Canon.Bridge.Proofs.QHolonomic.KnotGroup
import Canon.Other.Proofs.Lemmas.CharacterVariety.ReducedCoordinateRing
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LeTran.TwoBridgeCharacters

/-!
# Components of the character ring of a two-bridge knot

The older theorem of Lê and Tran on the characters of a hyperbolic two-bridge knot is read for
knots of the 3-sphere: the universal character ring is reduced, and when it has two minimal
primes the characters are the abelian ones and one further component, in which the non-abelian
characters are dense.

## Main statements

* `Export.CharacterComponents.isReduced_and_irreducibleComponents_eq`
* `Export.CharacterComponents.closure_sdiff_abelianCharacters`
-/

open AlgebraicSet CharacterVariety Metric Topology
open scoped Manifold

namespace Export.CharacterComponents

variable {G : Type*} [Group G] [Group.FG G]

omit [Group.FG G] in
/-- Isomorphic rings have equally many minimal primes. -/
theorem ncard_minimalPrimes_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (f : R ≃+* S) :
    (minimalPrimes R).ncard = (minimalPrimes S).ncard := by
  have hi := Ideal.comap_minimalPrimes_eq_of_surjective (f := (f : R →+* S)) f.surjective ⊥
  rw [Ideal.comap_bot_of_injective (f : R →+* S) f.injective] at hi
  show (Ideal.minimalPrimes (⊥ : Ideal R)).ncard = (Ideal.minimalPrimes (⊥ : Ideal S)).ncard
  rw [hi, Set.ncard_image_of_injective _
    (Ideal.comap_injective_of_surjective (f : R →+* S) f.surjective)]

/-- When the universal character ring is reduced its minimal primes are as many as the
irreducible components of the characters. -/
theorem ncard_minimalPrimes_charRing [IsReduced (CharRing ℂ G)] :
    (minimalPrimes (CharRing ℂ G)).ncard =
      (AlgebraicSet.irreducibleComponents (characterCoordinateRing G)).ncard := by
  have := (isReduced_charRing_iff G).1 inferInstance
  obtain ⟨e, -⟩ := Canon.CharacterVariety.exists_equiv_coordinateRing (G := G)
  rw [← ncard_componentIdeals G]
  exact ncard_minimalPrimes_of_ringEquiv ((charRingEquiv G).trans e).toRingEquiv

omit [Group.FG G] in
/-- Isomorphic groups have isomorphic rings of functions on characters, so equally many
components. -/
theorem ncard_minimalPrimes_of_mulEquiv {H : Type*} [Group H] (e : G ≃* H) :
    (minimalPrimes (characterCoordinateRing G)).ncard =
      (minimalPrimes (characterCoordinateRing H)).ncard := by
  let f : characterCoordinateRing G ≃+* characterCoordinateRing H :=
    { toFun := fun a => ⟨_, comp_mem_characterCoordinateRing e.toMonoidHom a.2⟩
      invFun := fun a => ⟨_, comp_mem_characterCoordinateRing e.symm.toMonoidHom a.2⟩
      left_inv := fun a => Subtype.ext (funext fun χ => congrArg a.1 (Subtype.ext
        (funext fun g => congrArg χ.1 (e.symm_apply_apply g))))
      right_inv := fun a => Subtype.ext (funext fun χ => congrArg a.1 (Subtype.ext
        (funext fun g => congrArg χ.1 (e.apply_symm_apply g))))
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact ncard_minimalPrimes_of_ringEquiv f

omit [Group.FG G] in
/-- A component different from the abelian one is the closure of its non-abelian characters. -/
theorem closure_sdiff_abelianCharacters {C : Set (characterSet G)}
    (hne : C ≠ abelianCharacters G)
    (hC : AlgebraicSet.irreducibleComponents (characterCoordinateRing G) =
      {abelianCharacters G, C}) :
    @closure _ (zariskiTopology (characterCoordinateRing G)) (C \ abelianCharacters G) = C := by
  let _ := zariskiTopology (characterCoordinateRing G)
  have hA : abelianCharacters G ∈ _root_.irreducibleComponents (characterSet G) :=
    hC.symm.subset (Set.mem_insert _ _)
  have hCm : C ∈ _root_.irreducibleComponents (characterSet G) :=
    hC.symm.subset (Set.mem_insert_of_mem _ rfl)
  have hclA := isClosed_of_mem_irreducibleComponents _ hA
  have hclC := isClosed_of_mem_irreducibleComponents _ hCm
  refine Set.Subset.antisymm (hclC.closure_subset_iff.2 Set.sdiff_subset) ?_
  rcases (isPreirreducible_iff_isClosed_union_isClosed.1 hCm.1.2) _ _ isClosed_closure hclA
      (fun χ (hχ : χ ∈ C) => (em (χ ∈ abelianCharacters G)).symm.imp
        (fun h => subset_closure (⟨hχ, h⟩ : χ ∈ C \ abelianCharacters G)) id) with h | h
  · exact h
  · exact absurd (h.antisymm (hCm.2 hA.1 h)) hne

/-- A hyperbolic two-bridge knot of the 3-sphere has a reduced universal character ring at each
base point, and if this has two minimal primes the characters form two components, the abelian
one and one other. -/
theorem isReduced_and_irreducibleComponents_eq
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p : ℕ} {m : ℤ}
    (h : Knot.IsTwoBridge p m K) (hK : K.IsHyperbolic) (x : K.complement) :
    IsReduced (CharRing ℂ (FundamentalGroup K.complement x)) ∧
      ((minimalPrimes (CharRing ℂ (FundamentalGroup K.complement x))).ncard = 2 →
        ∃ C, C ≠ abelianCharacters (FundamentalGroup K.complement x) ∧
          AlgebraicSet.irreducibleComponents
              (characterCoordinateRing (FundamentalGroup K.complement x)) =
            {abelianCharacters (FundamentalGroup K.complement x), C}) := by
  obtain ⟨-, K₀, hiso, hbr, -⟩ := h
  obtain ⟨q, n, -, -, l, hl, -⟩ := Knot.exists_isTwoBridgeOfType_of_bridgeNumber_eq_two hbr
  have hhyp := (hK.isHyperbolicKnot_and_hasHyperbolicVolume hiso.symm).1
  have hc : 0 < (Canon.UnorientedVirtualTangleDiagram.denominatorClosure
      (Canon.UnorientedVirtualTangleDiagram.rationalTangle l)).numCrossings :=
    Nat.pos_of_ne_zero fun h0 => Canon.not_isUnknot_of_isHyperbolicKnot hhyp
      (hl.isUnknot_of_numCrossings_le_one (hl.numComponents_eq.trans K₀.toPeriodOneKnot.2)
        (h0.le.trans zero_le_one))
  have hred : IsReduced (CharRing ℂ (FundamentalGroup K.complement x)) :=
    (Knot.isReduced_characterRing_iff hiso.symm x).1 fun y =>
      Canon.CharacterVariety.isReduced_characterRing_of_represents hl hc y
  refine ⟨hred, fun h2 => (Knot.hasAbelianAndNonabelianComponent_iff hiso.symm x).1 fun y =>
    Canon.CharacterVariety.hasAbelianAndNonabelianComponent_of_represents hl hc y ?_⟩
  have := Knot.Link.pathConnectedSpace_complement_knot K
  have := Knot.Link.fg_fundamentalGroup_complement K x
  rw [ncard_minimalPrimes_charRing, AlgebraicSet.ncard_irreducibleComponents _
    characterCoordinateRing.exists_forall_eq_apply] at h2
  obtain ⟨e⟩ := Knot.nonempty_mulEquiv_knotGroup hiso.symm x y
  exact (ncard_minimalPrimes_of_mulEquiv e.symm).symm.trans h2

end Export.CharacterComponents
