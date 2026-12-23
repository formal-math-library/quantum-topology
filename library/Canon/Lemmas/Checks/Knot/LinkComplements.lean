/-
Inequivalent links of the 3-sphere with homeomorphic complements.
-/
import Canon.Knot.Ambient
import Canon.Knot.SphereUnknot
import Canon.Lemmas.Kirby.TrefoilSphere
import Canon.Lemmas.Kirby.TwistLinking
import Canon.Lemmas.Knot.CarrierRange
import Canon.Lemmas.Knot.GreatCircleGroup
import Canon.Lemmas.Knot.TorusKnotSwap

/-!
# Links are not determined by their complements

Equivalent links have homeomorphic complements, and the converse fails for links with two
components, as Whitehead observed.  A full twist about a great circle `U` of the 3-sphere is a
homeomorphism of the complement of `U`.  It carries the torus knot `T(2, 1)`, which is unknotted,
to the trefoil `T(2, 3)`.  So `U` together with the one and `U` together with the other have
homeomorphic complements, although no homeomorphism of the sphere carries one link to the other:
both components of the first link are unknotted.

## Main result

* `Checks.LinkComplements.nonempty_homeomorph_compl_and_not_coarseEquivalent`
-/

open Knot Metric
open scoped Manifold ContDiff

namespace Checks.LinkComplements

/-- The 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A full twist about the great circle carries the torus knot `T(2, 1)` to `T(2, 3)`. -/
theorem fullTwistSphere_torusKnot (h : Int.gcd 2 1 = 1) (h' : Int.gcd 2 3 = 1) (t : ℝ) :
    Kirby.fullTwistSphere 1 (torusKnot 2 1 h 0 t) = torusKnot 2 3 h' 0 t := by
  refine Subtype.ext ?_
  rw [Kirby.coe_fullTwistSphere, coe_torusKnot, Kirby.fullTwist_torusPoint _ _ (by positivity),
    coe_torusKnot]
  congr 1
  push_cast
  ring

/-- A full twist `τ` about the great circle `U` is a bijection of the sphere that preserves `U` and
is continuous, with its inverse, away from `U`.  So the complements of `U ∪ S` and `U ∪ τ(S)` are
homeomorphic. -/
theorem nonempty_homeomorph_compl (S : Set S3) :
    Nonempty (((sphereUnknot ∪ S)ᶜ : Set S3) ≃ₜ
      ((sphereUnknot ∪ Kirby.fullTwistSphere 1 '' S)ᶜ : Set S3)) := by
  have hinv : ∀ m k : ℤ, m + k = 0 → ∀ x : S3,
      Kirby.fullTwistSphere m (Kirby.fullTwistSphere k x) = x := fun m k h x => by
    rw [Kirby.fullTwistSphere_fullTwistSphere, h]
    exact Subtype.ext (Kirby.fullTwist_zero x)
  have hcont : ∀ m : ℤ, ∀ x ∉ sphereUnknot, ContinuousAt (Kirby.fullTwistSphere m) x :=
    fun m x hx => (Kirby.contMDiffAt_fullTwistSphere m (by
      change x ∉ SphereTube.greatCircle.carrier
      rwa [SphereTube.carrier_greatCircle])).continuousAt
  refine ⟨⟨⟨fun x => ⟨Kirby.fullTwistSphere 1 x, ?_⟩, fun y => ⟨Kirby.fullTwistSphere (-1) y, ?_⟩,
    fun x => Subtype.ext (hinv _ _ (by norm_num) x),
    fun y => Subtype.ext (hinv _ _ (by norm_num) y)⟩, ?_, ?_⟩⟩
  · rintro (h | ⟨s, hs, h⟩)
    · exact x.2 (Or.inl h)
    · exact x.2 (Or.inr (Kirby.fullTwistSphere_injective 1 h ▸ hs))
  · rintro (h | h)
    · exact y.2 (Or.inl h)
    · exact y.2 (Or.inr ⟨_, h, hinv _ _ (by norm_num) y⟩)
  · refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x => ?_) _
    exact (hcont 1 x fun h => x.2 (Or.inl h)).comp continuousAt_subtype_val
  · refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun y => ?_) _
    exact (hcont (-1) y fun h => y.2 (Or.inl h)).comp continuousAt_subtype_val

/-- Isotopic links of the sphere are coarsely equivalent. -/
theorem coarseEquivalent_of_isotopicB {n : ℕ} {L L' : Link (𝓡 3) S3 n} (h : L.IsotopicB L') :
    CoarseEquivalent L.carrier L'.carrier := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨φ, hφ⟩ := h.exists_homeomorph_sphere
  exact ⟨φ, Link.image_carrier_eq_of_forall hφ⟩

/-- The torus knot `T(2, 1)` is unknotted. -/
theorem coarseEquivalent_torusKnot_sphereUnknot (h : Int.gcd 2 1 = 1) :
    CoarseEquivalent (torusKnot 2 1 h).carrier sphereUnknot := by
  have h1 := coarseEquivalent_of_isotopicB ((torusKnot_isotopic_swap 2 1 h (by decide)).trans
    (SphereTube.greatCircle_isotopic_torusKnot_one 2 (by decide)).symm)
  rwa [SphereTube.carrier_greatCircle] at h1

/-- The torus knot `T(2, 3)` is knotted. -/
theorem not_coarseEquivalent_torusKnot_sphereUnknot (h : Int.gcd 2 3 = 1) :
    ¬ CoarseEquivalent (torusKnot 2 3 h).carrier sphereUnknot := by
  rintro ⟨f, hf⟩
  have h32 : Int.gcd 3 2 = 1 := by decide
  obtain ⟨g, hg⟩ := coarseEquivalent_of_isotopicB (torusKnot_isotopic_swap 3 2 h32 h)
  refine Kirby.not_exists_homeomorph_image_range_torusKnot_three_two h32 ⟨g.trans f, ?_⟩
  rw [← Link.carrier_eq_range]
  exact (Set.image_comp f g _).trans (by rw [hg, hf]; rfl)

/-- A homeomorphism that carries the union of two disjoint closed connected sets `A`, `A'` onto the
union of two such sets `B`, `B'` carries `A` or `A'` onto `B`. -/
theorem coarseEquivalent_or_of_union {M : Type*} [TopologicalSpace M] {A A' B B' : Set M}
    (hA : IsConnected A) (hA' : IsConnected A') (hB : IsConnected B) (hcA : IsClosed A)
    (hcA' : IsClosed A') (hcB : IsClosed B) (hcB' : IsClosed B') (hAA' : Disjoint A A')
    (hBB' : Disjoint B B') (h : CoarseEquivalent (A ∪ A') (B ∪ B')) :
    CoarseEquivalent A B ∨ CoarseEquivalent A' B := by
  obtain ⟨f, hf⟩ := h
  have key : ∀ C, IsConnected C → f '' C ⊆ B ∪ B' → B ⊆ f '' C → CoarseEquivalent C B :=
    fun C hC h1 h2 => by
      refine ⟨f, Set.Subset.antisymm ?_ h2⟩
      refine ((isPreconnected_iff_subset_of_disjoint_closed.1
        (hC.image f f.continuous.continuousOn).isPreconnected) B B' hcB hcB' h1
        (by rw [hBB'.inter_eq, Set.inter_empty])).resolve_right fun h3 => ?_
      obtain ⟨b, hb⟩ := hB.nonempty
      exact Set.disjoint_left.1 hBB' hb (h3 (h2 hb))
  rw [Set.image_union] at hf
  refine ((isPreconnected_iff_subset_of_disjoint_closed.1 hB.isPreconnected) (f '' A) (f '' A')
    (f.isClosedMap _ hcA) (f.isClosedMap _ hcA') (hf ▸ Set.subset_union_left) ?_).imp
    (key A hA (hf ▸ Set.subset_union_left)) (key A' hA' (hf ▸ Set.subset_union_right))
  rw [((Set.disjoint_image_iff f.injective).2 hAA').inter_eq, Set.inter_empty]

/-- **Inequivalent links with homeomorphic complements.**  The great circle together with the
unknotted torus knot `T(2, 1)`, and the great circle together with the trefoil `T(2, 3)`, have
homeomorphic complements, but no homeomorphism of the sphere carries the one link to the other. -/
theorem nonempty_homeomorph_compl_and_not_coarseEquivalent (h : Int.gcd 2 1 = 1)
    (h' : Int.gcd 2 3 = 1) :
    Nonempty (((sphereUnknot ∪ (torusKnot 2 1 h).carrier)ᶜ : Set S3) ≃ₜ
        ((sphereUnknot ∪ (torusKnot 2 3 h').carrier)ᶜ : Set S3)) ∧
      ¬ CoarseEquivalent (sphereUnknot ∪ (torusKnot 2 1 h).carrier)
        (sphereUnknot ∪ (torusKnot 2 3 h').carrier) := by
  constructor
  · have himage : Kirby.fullTwistSphere 1 '' (torusKnot 2 1 h).carrier =
        (torusKnot 2 3 h').carrier := by
      ext x
      simp [Link.carrier, fullTwistSphere_torusKnot h h']
    rw [← himage]
    exact nonempty_homeomorph_compl _
  · intro hc
    have hS : ∀ K : Link (𝓡 3) S3 1, IsConnected K.carrier ∧ IsClosed K.carrier := fun K => by
      rw [K.carrier_eq_range]
      exact ⟨isConnected_range (K.contMDiff 0).continuous, ((K.periodic 0).compact_of_continuous
        (by positivity) (K.contMDiff 0).continuous).isClosed⟩
    have hU := hS SphereTube.greatCircle
    rw [SphereTube.carrier_greatCircle] at hU
    have hdisj : ∀ (q : ℤ) (hq : Int.gcd 2 q = 1),
        Disjoint sphereUnknot (torusKnot 2 q hq).carrier := fun q hq => by
      refine Set.disjoint_left.2 fun x hx hx' => ?_
      rw [Link.carrier_eq_range] at hx'
      obtain ⟨t, rfl⟩ := hx'
      obtain ⟨h2, h3⟩ := hx
      rw [coe_torusKnot, torusPoint.apply_two] at h2
      rw [coe_torusKnot, torusPoint.apply_three] at h3
      have hr : (1 : ℝ) / √2 ≠ 0 := by positivity
      nlinarith [Real.sin_sq_add_cos_sq (((2 : ℤ) : ℝ) * t), (mul_eq_zero.1 h2).resolve_left hr,
        (mul_eq_zero.1 h3).resolve_left hr]
    refine not_coarseEquivalent_torusKnot_sphereUnknot h' ?_
    rcases coarseEquivalent_or_of_union (B := (torusKnot 2 3 h').carrier) (B' := sphereUnknot)
      hU.1 (hS _).1 (hS _).1 hU.2 (hS _).2 (hS _).2 hU.2 (hdisj 1 h) (hdisj 3 h').symm
      (by rwa [Set.union_comm _ sphereUnknot]) with ⟨f, hf⟩ | ⟨f, hf⟩
    · exact ⟨f.symm, by rw [← hf]; exact f.toEquiv.symm_image_image _⟩
    · obtain ⟨g, hg⟩ := coarseEquivalent_torusKnot_sphereUnknot h
      refine ⟨f.symm.trans g, (Set.image_comp g f.symm _).trans ?_⟩
      rw [← hf, ← hg]
      exact congrArg (g '' ·) (f.toEquiv.symm_image_image _)

end Checks.LinkComplements
