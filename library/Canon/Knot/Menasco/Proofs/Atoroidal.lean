/-
Prime non-split alternating links are atoroidal: proof.
-/
import Canon.Bridge.Proofs.Hyperbolic.Knot
import Canon.Bridge.Proofs.Knot.Menasco.BoundaryTorusInjective
import Canon.Bridge.Proofs.Knot.Menasco.LinkComplement
import Canon.Bridge.Proofs.Knot.Menasco.LinkTorus
import Canon.Bridge.Proofs.Knot.Menasco.MeridianGroup
import Canon.Bridge.Proofs.Knot.Menasco.PrimeDiagramOfLink
import Canon.Bridge.Proofs.Knot.Menasco.ReducedDiagram
import Canon.Bridge.Proofs.Manifold3.EssentialTorus
import Canon.Knot.Menasco.Statements
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.Menasco.UnknotSummand
import Canon.Lemmas.Knot.SplitIsotopy
import Canon.Lemmas.Knot.SplitSphere
import Canon.Lemmas.Knot.SumHomCount
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.Knot.UnknotGroup

/-!
# Prime alternating links are atoroidal

The proof of the third of Menasco's theorems.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold

attribute [local instance 10] TopCat.of.chartedSpace

namespace Knot

/-- A trivial link with two components or more is split. -/
theorem isSplitLink_of_unorientedEquivalent_trivialLink {n : ℕ} (hn : 1 < n)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.UnorientedEquivalent (trivialLink n)) : L.IsSplitLink := by
  obtain ⟨σ, ε, h⟩ := h.symm
  refine (Link.IsotopicB.isSplitLink_iff
    ((((unlink_isotopic_trivialLink n).reindex σ).reorient ε).trans h)).1 ?_
  refine Link.isSplitLink_of_forall_inner_lt (EuclideanSpace.single 0 1) (3 / 2)
    {i | (σ i : ℕ) = 0} ⟨σ.symm ⟨0, hn.pos⟩, by simp⟩ ⟨σ.symm ⟨1, hn⟩, by simp⟩
    (fun i (hi : (σ i : ℕ) = 0) t => ?_) fun i (hi : ¬(σ i : ℕ) = 0) t => ?_
  · rw [Link.reorient_apply, Link.reindex_apply, unlink_apply_eq, unlinkCurve,
      EuclideanSpace.inner_single_left]
    simp [hi]
    linarith [Real.cos_le_one (Link.flip (ε i) t)]
  · rw [Link.reorient_apply, Link.reindex_apply, unlink_apply_eq, unlinkCurve,
      EuclideanSpace.inner_single_left]
    have h1 : (1 : ℝ) ≤ (σ i : ℕ) := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hi)
    simp
    linarith [Real.neg_one_le_cos (Link.flip (ε i) t)]

/-- No subgroup of the integers is a product of two infinite cyclic groups. -/
theorem not_injective_monoidHom_int (f : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ) :
    ¬Injective f := by
  intro hf
  set a := Multiplicative.toAdd (f (.ofAdd 1, 1))
  set b := Multiplicative.toAdd (f (1, .ofAdd 1))
  have h : f ((Multiplicative.ofAdd (1 : ℤ), 1) ^ b * (1, Multiplicative.ofAdd (1 : ℤ)) ^ (-a))
      = f 1 := by
    apply Multiplicative.toAdd.injective
    simp only [map_mul, map_zpow, map_one, toAdd_mul, toAdd_zpow, toAdd_one, smul_eq_mul]
    ring
  have h' := hf h
  simp only [Prod.ext_iff, Prod.fst_mul, Prod.snd_mul, Prod.pow_fst, Prod.pow_snd, one_zpow,
    mul_one, one_mul, Prod.fst_one, Prod.snd_one, ← ofAdd_zsmul, smul_eq_mul,
    ofAdd_eq_one] at h'
  have ha : f (Multiplicative.ofAdd 1, 1) = f 1 := by
    apply Multiplicative.toAdd.injective
    show a = Multiplicative.toAdd (f 1)
    rw [map_one, toAdd_one]
    omega
  simpa [Prod.ext_iff] using congrArg Multiplicative.toAdd (congrArg Prod.fst (hf ha))

/-- The exterior of a trivial knot of the 3-sphere has no essential torus. -/
theorem not_exists_isEssentialTorus_exterior_of_unknot
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : L.IsotopicB unknot)
    (T : Tube L.toSphere) : ¬∃ S : Set ↥T.exterior, Manifold3.IsEssentialTorus S := by
  rintro ⟨S, hS⟩
  have : CompactSpace T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  obtain ⟨⟨⟨φ⟩, -, -, hinj⟩, -⟩ :=
    (Manifold3.isEssentialTorus_iff_isEssentialTorus hS.2.2.1.1).1 hS
  let s : S := φ.symm (1, 1)
  let z : L.toSphere.complement := T.exteriorInclusion s.1
  -- the group of the complement is infinite cyclic
  have := pathConnectedSpace_compl_range L
  have := pathConnectedSpace_compl_range unknot
  obtain ⟨x⟩ : Nonempty ↥(range (L 0))ᶜ := inferInstance
  obtain ⟨y⟩ : Nonempty ↥(range (unknot 0))ᶜ := inferInstance
  obtain ⟨q, hq⟩ := exists_notMem_carrier_unknot_toSphere
  obtain ⟨e₁⟩ := nonempty_mulEquiv_fundamentalGroup_complement_toSphere L x z
  obtain ⟨e₂⟩ := (Link.IsotopicB.refl L).nonempty_mulEquiv_fundamentalGroup_compl_range
    ⟨x.1, by rw [carrier_eq_range_of_knot]; exact x.2⟩ x
  obtain ⟨e₃⟩ := h.nonempty_mulEquiv_fundamentalGroup_compl_range
    ⟨x.1, by rw [carrier_eq_range_of_knot]; exact x.2⟩ y
  obtain ⟨e₄⟩ := nonempty_mulEquiv_fundamentalGroup_complement_toSphere unknot y ⟨q, hq⟩
  let e : FundamentalGroup L.toSphere.complement z ≃* Multiplicative ℤ :=
    e₁.trans (e₂.symm.trans (e₃.trans (e₄.symm.trans (unknotGroupEquiv ⟨q, hq⟩))))
  let τ : Multiplicative ℤ × Multiplicative ℤ ≃* FundamentalGroup S s :=
    ((MulEquiv.ofBijective _ (Canon.fundamentalGroup_map_bijective_of_homeomorph φ s)).trans
      (FundamentalGroup.torusEquiv (φ s).1 (φ s).2)).symm
  let g : FundamentalGroup T.exterior s.1 ≃* FundamentalGroup L.toSphere.complement z :=
    FundamentalGroup.mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv s.1
  refine not_injective_monoidHom_int ((e.toMonoidHom.comp g.toMonoidHom).comp
    ((FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ s).comp τ.toMonoidHom)) ?_
  exact (e.injective.comp g.injective).comp ((hinj s).comp τ.injective)

/-- **Menasco's atoroidality theorem.**

Route: departs from Menasco, who puts a torus in normal position with respect to bubbles at the
crossings, and from the source, which surgers the torus along a disc around a meridian of a crossing
(Lemma 11.20) to an annulus that cannot be essential (Corollary 11.19); neither result is used. A
prime non-split alternating link has a reduced prime alternating diagram
(`Knot.Link.exists_isReduced_isPrime_diagram`), whose Dehn complex is a square complex of
non-positive curvature with the group of the link; acting on the trees of its walls, a free abelian
group of rank two there commutes with a meridian, unless two meridians generate the group and a
power of their quotient is central (`Knot.exists_meridians_sphere`). The tree dual to an
incompressible torus then has it parallel to a boundary torus
(`Knot.Tube.not_exists_isEssentialTorus_of_meridians`). For the trivial knot the group is infinite
cyclic. -/
theorem not_exists_isEssentialTorus_exterior_of_isAlternating_proved {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : 0 < n) (hL : L.IsAlternating)
    (hs : ¬L.IsSplitLink)
    (hp : L.toSphere.IsPrime ∨ L.UnorientedEquivalent (trivialLink n))
    (T : Tube L.toSphere) : ¬∃ S : Set ↥T.exterior, Manifold3.IsEssentialTorus S := by
  rcases hp with hp | hp
  · obtain ⟨D, o, hD, hc, hr, ha, hpD, hx⟩ :=
      L.exists_isReduced_isPrime_diagram hn hL hs hp
    have : NeZero n := ⟨hn.ne'⟩
    have := L.toSphere.pathConnectedSpace_complement_sphere
    have hirr := L.isIrreducible_complement hn hs
    have hk : n = 1 → ¬L.UnorientedEquivalent (trivialLink n) := by
      rintro rfl
      exact hD.not_unorientedEquivalent_trivialLink hc hr ha (zero_lt_one.trans hx)
    obtain ⟨x₀, Mer, hfix, hcent, hgroup⟩ :=
      exists_meridians_sphere hD hc hr ha hpD (⟨0, zero_lt_one.trans hx⟩, 0) T
    exact T.not_exists_isEssentialTorus_of_meridians
      (L.toSphere.subsingleton_piTwo_complement T hirr) Link.isOrientableManifold_complement hirr
      (T.isPi1Injective_boundaryTorus_of_not_isSplitLink hn hs hk) Mer hfix hcent hgroup
  · rcases (show n = 1 ∨ 1 < n by omega) with rfl | h1
    · exact not_exists_isEssentialTorus_exterior_of_unknot
        (Link.isotopicB_unknot_of_unorientedEquivalent hp) T
    · exact absurd (isSplitLink_of_unorientedEquivalent_trivialLink h1 hp) hs

end Knot

end
