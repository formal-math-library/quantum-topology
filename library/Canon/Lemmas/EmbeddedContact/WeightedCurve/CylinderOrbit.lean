/-
Cylinders which are images of holomorphic curves lie over closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Index.EndTurns
import Canon.Lemmas.EmbeddedContact.IndexLimits.FamilyIndex
import Canon.Lemmas.EmbeddedContact.Nearby.FarPoints
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Translation
import Canon.Lemmas.FloerApplications.Taubes.Surface.Height

/-!
# Cylinders over closed orbits

At large heights a punctured holomorphic curve is near the closed orbits at its ends.  So if its
image is the product of the line with a set, this set is one of them.

## Main result

* `EmbeddedContact.Parametrisation.IsTamedCurve.mem_reebOrbits`
-/

open FarFloer.Taubes Manifold3 Set Topology
open scoped ContDiff Manifold

namespace EmbeddedContact.Parametrisation

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {u : Parametrisation M}

/-- **A cylinder** which is the image of a holomorphic curve lies over a closed orbit. -/
theorem IsTamedCurve.mem_reebOrbits (hα : IsContactForm o α) (hu : u.IsTamedCurve α X) {C : Set M}
    (h : u.image = univ ×ˢ C) : C ∈ reebOrbits α := by
  have := hu.2.1
  choose! σ O k hO using hu.2.2.2.2.2.2.1
  have hC : IsClosed C := by
    convert (hu.isClosed_image hα).preimage (Continuous.prodMk_right (0 : ℝ)) using 1
    ext x
    simp [h]
  have hmem {z : u.Domain} (hz : z ∈ u.interior) : (u.map z).2 ∈ C :=
    (h.subset (mem_image_of_mem u.map hz)).2
  -- the orbits at the ends lie in the set
  have h1 (p) (hp : p ∈ u.punctures) : O p ⊆ C := by
    obtain ⟨hk, γ, T, c, hγ, hγO, -, hW⟩ := hO p hp
    rw [← hγO]
    rintro _ ⟨a, rfl⟩
    by_contra ha
    have h2 : {q : M × M | q.1 ∉ C ∨ q.2 ≠ γ a} ∈ 𝓝ˢ (diagonal M) :=
      ((hC.isOpen_compl.preimage continuous_fst).union
        (isOpen_ne.preimage continuous_snd)).mem_nhdsSet.2 fun q (hq : q.1 = q.2) =>
          or_iff_not_imp_right.2 fun h hC => ha (not_not.1 h ▸ hq ▸ hC)
    obtain ⟨r, h3, h4⟩ := ((hW _ h2).and
      (eventually_endPoint (σ p) (eventually_mem_interior p))).exists
    refine (h3 ((a - c) / (k p * T))).elim (fun h => h (hmem (h4 _))) fun h => h ?_
    have h5 : (k p * T : ℝ) ≠ 0 := (mul_pos (Nat.cast_pos.2 hk) hγ.1).ne'
    rw [mul_div_cancel₀ _ h5, add_sub_cancel]
  have h2 : C ⊆ ⋃ p ∈ u.punctures, O p := fun x hx => by
    by_contra hx'
    obtain ⟨S, hS⟩ := hu.exists_forall_of_eventually (A := fun z => (u.map z).2 ≠ x) fun p hp =>
      (((hO p hp).tendsToEnd hα).near (N := {x}ᶜ) (isOpen_compl_singleton.mem_nhdsSet.2
        fun y hy e => hx' (mem_biUnion hp (mem_singleton_iff.1 e ▸ hy)))).mono
          fun z hz => hz 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨z, hz, hzx⟩ : ((|S| + 1, x) : ℝ × M) ∈ u.image := h ▸ ⟨trivial, hx⟩
    refine hS z hz ?_ (by rw [hzx])
    rw [hzx]
    exact (le_abs_self S).trans_lt ((lt_add_one _).trans_le (le_abs_self _))
  obtain ⟨z, hz, -⟩ := hu.2.2.2.2.2.2.2
  obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 (h2 (hmem hz))
  have hOr (q) (hq : q ∈ u.punctures) : O q ∈ reebOrbits α := (hO q hq).mem_reebOrbits
  have hcl (q) (hq : q ∈ u.punctures) : IsClosed (O q) :=
    (isCompact_of_mem_reebOrbits hα (hOr q hq)).isClosed
  have h3 : IsPreconnected C := by
    convert hu.isPreconnected_interior.image (fun z => (u.map z).2) hu.2.2.2.2.1.continuousOn.snd
    refine Subset.antisymm (fun x hx => ?_) (image_subset_iff.2 fun z hz => hmem hz)
    obtain ⟨z, hz, hzx⟩ : ((0, x) : ℝ × M) ∈ u.image := h ▸ ⟨trivial, hx⟩
    exact ⟨z, hz, by simp [hzx]⟩
  -- it is one of them, since it is connected
  suffices h4 : C ⊆ O p from h4.antisymm (h1 p hp) ▸ hOr p hp
  intro x hx
  by_contra hxp
  have h5 {y : M} (hy : y ∈ C) (hyp : y ∉ O p) :
      y ∈ ⋃ q ∈ {q | q ∈ u.punctures ∧ O q ≠ O p}, O q := by
    obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 (h2 hy)
    exact mem_biUnion ⟨hq, fun h => hyp (h ▸ hyq)⟩ hyq
  obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 h3 (O p) _ (hcl p hp)
    (Finite.isClosed_biUnion (u.punctures.finite_toSet.subset fun q hq => hq.1)
      fun q hq => hcl q hq.1) (fun y hy => or_iff_not_imp_left.2 (h5 hy)) ⟨_, hmem hz, hzp⟩
    ⟨x, hx, h5 hx hxp⟩
  obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy'
  exact hq.2 (eq_of_mem_reebOrbits hα (hOr q hq.1) (hOr p hp) hyq hy)

end EmbeddedContact.Parametrisation
