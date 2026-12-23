/-
Cyclic fillings of a cusped manifold and the curve of characters of the norm.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.FillingGroup
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.NormCurve
import Canon.Lemmas.Hyperbolic.LiftedHolonomy
import Canon.Lemmas.Manifold3.CyclicSurgery.Minimal.Curve
import Canon.Lemmas.Manifold3.CyclicSurgery.Seminorm.CurveNorm
import Canon.Manifold3.SlopeDistance

/-!
# The cyclic surgery bound for a cusped manifold, up to its ideal points

Let the interior of a compact orientable manifold bounded by one torus have a complete structure
of finite volume and let the first Betti number be at most one.  A cyclic filling makes the
slope minimise the zeros of the trace discriminants at every point of the curve of the norm that is
no ideal point.  So two such
slopes are at distance at most one as soon as, at the ideal points where the trace of one of
them is regular, the traces of the lattice are regular and its discriminant vanishes least.

## Main results

* `Hyperbolic.CompleteStructure.exists_curve_slopeDistance_le_one`
-/

noncomputable section

open Set AlgebraicSet CharacterVariety
open scoped Manifold ContDiff MatrixGroups

namespace Hyperbolic.CompleteStructure

/-- The surjection of the preimage of a group in `SL(2, ℂ)` onto it has a central kernel of
exponent two. -/
theorem ker_subgroupComap_moebius_le (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) :
    (∀ z ∈ (moebius.subgroupComap Γ).ker, z ^ 2 = 1) ∧
      (moebius.subgroupComap Γ).ker ≤ Subgroup.center (Γ.comap moebius) := by
  have key : ∀ z ∈ (moebius.subgroupComap Γ).ker, (z : SL(2, ℂ)) = 1 ∨ (z : SL(2, ℂ)) = -1 :=
    fun z hz => eq_or_eq_neg_of_moebius_eq (by
      rw [map_one]
      exact congrArg Subtype.val (MonoidHom.mem_ker.1 hz))
  refine ⟨fun z hz => Subtype.ext ?_, fun z hz => ?_⟩
  · rcases key z hz with e | e <;> simp [e, sq]
  refine Subgroup.mem_center_iff.2 fun y => Subtype.ext ?_
  rcases key z hz with e | e <;> simp [e]

/-- A relation modulo commutators between the images of any two elements under a surjection with
kernel of exponent two lifts. -/
theorem exists_zpow_mul_zpow_mem_commutator {G Γ : Type*} [Group G] [Group Γ] (π : G →* Γ)
    (hπ : Function.Surjective π) (hker : ∀ z ∈ π.ker, z ^ 2 = 1)
    (hrank : ∀ x y : Γ, ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ x ^ m * y ^ n ∈ commutator Γ) (x y : G) :
    ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ x ^ m * y ^ n ∈ commutator G := by
  obtain ⟨m, n, hmn, hxy⟩ := hrank (π x) (π y)
  refine ⟨2 * m, 2 * n, by omega, ?_⟩
  have hmem : x ^ m * y ^ n ∈ ((commutator G).map π).comap π := by
    rw [commutator_def G, Subgroup.map_commutator, Subgroup.map_top_of_surjective π hπ,
      ← commutator_def, Subgroup.mem_comap, map_mul, map_zpow, map_zpow]
    exact hxy
  rw [Subgroup.comap_map_eq, ← SetLike.mem_coe, Subgroup.normal_mul] at hmem
  obtain ⟨c, hc, z, hz, hcz⟩ := hmem
  rw [← Abelianization.ker_of, SetLike.mem_coe, MonoidHom.mem_ker] at hc
  rw [← Abelianization.ker_of, MonoidHom.mem_ker]
  rw [map_mul, map_zpow, map_zpow, mul_comm 2 m, mul_comm 2 n, zpow_mul, zpow_mul, ← mul_zpow,
    ← map_zpow, ← map_zpow, ← map_mul, ← hcz, map_mul, hc, one_mul, zpow_ofNat, ← map_pow,
    hker z hz, map_one]

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **The hyperbolic core of cyclic surgery.** If the interior of a compact orientable manifold
bounded by one torus has a complete structure of finite volume whose group has abelianisation of
rank at most one and two slopes have fillings with cyclic groups, then there are a group `G` over the group of the structure, a lattice `ι`
and a curve of characters such that the slopes are at distance at most one provided that at each
ideal point at which the trace of one of them is regular, all traces of the lattice are regular
and its discriminant divides theirs. -/
theorem exists_curve_slopeDistance_le_one
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (T : Manifold3.BoundaryTori M 1)
    (S : CompleteStructure ((𝓡∂ 3).interior M)) (hvol : S.volume < ⊤)
    (hrank : ∀ x y : S.Γ, ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ x ^ m * y ^ n ∈ commutator S.Γ) {r₁ r₂ : ℤ × ℤ}
    (h₁ : IsCoprime r₁.1 r₁.2) (h₂ : IsCoprime r₂.1 r₂.2)
    (W₁ W₂ : Type u) [TopologicalSpace W₁] [TopologicalSpace W₂]
    (hW₁ : Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₁.1 r₁.2) W₁)
    (hW₂ : Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0))
      (fun _ => T.curve 0 r₂.1 r₂.2) W₂)
    (x₁ : W₁) [IsCyclic (FundamentalGroup W₁ x₁)]
    (x₂ : W₂) [IsCyclic (FundamentalGroup W₂ x₂)] :
    let G := S.Γ.comap moebius
    Group.FG G ∧ ∃ c : S.CuspBasis 1,
      (∀ p q, S.HasSlope Subtype.val (T.curve 0 p q) (c.meridian 0) (c.longitude 0) p q) ∧
      ∃ ι : Multiplicative (ℤ × ℤ) →* G,
        (∀ v : ℤ × ℤ, moebius.subgroupComap S.Γ (ι (.ofAdd v)) =
          c.meridian 0 ^ v.1 * c.longitude 0 ^ v.2) ∧
        ∃ C : Curve (characterCoordinateRing G), characterMapB G.subtype ∈ C.carrier ∧
          (∀ v : ℤ × ℤ, v ≠ 0 → ∀ z : ℂ,
            curveTrace C (ι (.ofAdd v)) ≠ algebraMap ℂ C.functionField z) ∧
          (∃ g h : G, curveTrace C (g * h * g⁻¹ * h⁻¹) ≠ 2) ∧
          ((∀ r, r = r₁ ∨ r = r₂ → ∀ x : Place ℂ C.functionField, C.IsIdealPoint x →
              curveTrace C (ι (.ofAdd r)) ∈ x.ring →
              (∀ v, curveTrace C (ι (.ofAdd v)) ∈ x.ring) ∧
                ∀ v, ∃ q ∈ x.ring, q * (curveTrace C (ι (.ofAdd r)) ^ 2 - 4) =
                  curveTrace C (ι (.ofAdd v)) ^ 2 - 4) →
            Manifold3.slopeDistance r₁ r₂ ≤ 1) := by
  intro G
  obtain ⟨hfg, hπ, c, hslope, ι, hι, C, hC, hne, g, h, hgh⟩ :=
    S.exists_curve_peripheral_nonconstant hor T hvol
  refine ⟨hfg, c, hslope, ι, hι, C, hC, hne, ⟨g, h, hgh⟩, fun hideal =>
    Manifold3.CyclicSurgery.slopeDistance_le_one_of_curve C ι hne h₁ h₂
      (fun r hr x hx => ?_) fun r hr x hx v => ?_⟩
  · by_cases hxi : C.IsIdealPoint x
    · exact (hideal r hr x hxi hx).1
    · exact fun v => not_not.1 fun hv => hxi ⟨_, hv⟩
  by_cases hxi : C.IsIdealPoint x
  · exact (hideal r hr x hxi (hx r)).2 v
  let a := ι (.ofAdd r)
  obtain ⟨hsq, hcentre⟩ := ker_subgroupComap_moebius_le S.Γ
  have key : ∀ (W : Type u) [TopologicalSpace W] (x : W) [IsCyclic (FundamentalGroup W x)],
      IsCoprime r.1 r.2 →
      Manifold3.IsDehnFilling M (fun _ : Unit => range (T.torus 0))
        (fun _ => T.curve 0 r.1 r.2) W →
      IsCyclic (G ⧸ (Subgroup.normalClosure {a} ⊔ Subgroup.center G)) := by
    intro W _ x _ hr hW
    obtain ⟨e⟩ := S.nonempty_fillingGroup_mulEquiv T 0 hr (hslope r.1 r.2).represents hW x
    rw [← hι r] at e
    have : IsCyclic (S.Γ ⧸ Subgroup.normalClosure {moebius.subgroupComap S.Γ a}) :=
      isCyclic_of_surjective e.toMonoidHom e.surjective
    exact isCyclic_quotient_of_ker_le (moebius.subgroupComap S.Γ) hπ _
      (Subgroup.mem_sup_left (Subgroup.subset_normalClosure rfl)) (hcentre.trans le_sup_right)
  have hc : IsCyclic (G ⧸ (Subgroup.normalClosure {a} ⊔ Subgroup.center G)) := by
    rcases hr with rfl | rfl
    · exact key W₁ x₁ h₁ hW₁
    · exact key W₂ x₂ h₂ hW₂
  exact Manifold3.CyclicSurgery.exists_mul_eq_curveTrace C x hxi ⟨g, h, hgh⟩ a
    (ι (.ofAdd v)) ((Commute.all _ _).map ι)
    (exists_zpow_mul_zpow_mem_commutator _ hπ hsq hrank)

end Hyperbolic.CompleteStructure

end
