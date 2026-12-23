/-
The invariant of Reshetikhin and Turaev under Kirby moves, given the translation of one move.
-/
import Canon.Bridge.Proofs.Kirby.Assembly
import Canon.Bridge.Proofs.WRT.Manifold
import Canon.Kirby.Moves
import Canon.Lemmas.WRT.LinkSum
import Canon.Lemmas.WRT.ValueField
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BandSlideInvariance

/-!
# The invariant of Reshetikhin and Turaev under Kirby moves

When a Kirby move of framed links of the sphere gives Kirby equivalent framed links of period one,
so does a sequence of isotopies and moves, and the values `τ_ζ` of the other part of the library, which are
invariant under its Kirby moves, are invariant under those of this library.  With the uniqueness
and the integrality of the sums and values this is the invariance theorem.

## Main results

* `Kirby.Equivalent.isKirbyEquivalent_of_bridge`: sequences of moves translate.
* `WRT.isLinkValue_eq_of_kirbyEquivalent_of_bridge`: the invariance theorem from the translation
  of one move.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Kirby

/-- Kirby equivalent framed links of the sphere correspond to Kirby equivalent framed links of
period one, given the translation of one move. -/
theorem Equivalent.isKirbyEquivalent_of_bridge
    (toOther : ∀ {m n : ℕ}
        {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
      {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      {F G : Canon.SpatialFramedLink}
      (a : Fin m ≃ Fin F.numComponents) (b : Fin n ≃ Fin G.numComponents),
      IsMove L L' → L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F a).toSphere → L'.IsotopicB
          (Knot.IntFramedLink.ofPeriodOne G b).toSphere →
        F.IsKirbyEquivalent G)
    {m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : Equivalent L L') {F G : Canon.SpatialFramedLink}
    (a : Fin m ≃ Fin F.numComponents) (b : Fin n ≃ Fin G.numComponents)
    (hF : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F a).toSphere)
    (hG : L'.IsotopicB (Knot.IntFramedLink.ofPeriodOne G b).toSphere) :
    F.IsKirbyEquivalent G := by
  suffices H : ∀ x y : Σ k, Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k,
      Relation.EqvGen (fun u v : Σ k, Knot.IntFramedLink (𝓡 3)
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k => u.2.IsotopicB v.2 ∨ IsMove u.2 v.2) x y →
        ∀ (F G : Canon.SpatialFramedLink) (a : Fin x.1 ≃ Fin F.numComponents)
          (b : Fin y.1 ≃ Fin G.numComponents),
          x.2.IsotopicB (Knot.IntFramedLink.ofPeriodOne F a).toSphere →
            y.2.IsotopicB (Knot.IntFramedLink.ofPeriodOne G b).toSphere → F.IsKirbyEquivalent G from
    H ⟨m, L⟩ ⟨n, L'⟩ h F G a b hF hG
  intro x y hxy
  induction hxy with
  | rel x y h =>
    intro F G a b hF hG
    rcases h with h | h
    · exact .rel _ _ (.inl ((Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere
        _ _).2 (hF.symm.trans (h.trans hG))))
    · exact toOther a b h hF hG
  | refl x =>
    intro F G a b hF hG
    exact .rel _ _ (.inl ((Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere
      _ _).2 (hF.symm.trans hG)))
  | symm x y _ ih =>
    intro F G a b hF hG
    exact .symm _ _ (ih G F b a hG hF)
  | trans x y z _ _ ih₁ ih₂ =>
    intro F G a b hF hG
    obtain ⟨K, c, hK⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne y.2
    exact .trans _ _ _ (ih₁ F K a c hF hK) (ih₂ K G c b hK hG)

end Kirby

namespace WRT

open Canon

/-- The invariance of the invariant of Reshetikhin and Turaev under Kirby moves, given the
translation of one move. -/
theorem isLinkValue_eq_of_kirbyEquivalent_of_bridge
    (toOther : ∀ {m n : ℕ}
        {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
      {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      {F G : SpatialFramedLink}
      (a : Fin m ≃ Fin F.numComponents) (b : Fin n ≃ Fin G.numComponents),
      Kirby.IsMove L L' → L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F a).toSphere → L'.IsotopicB
          (Knot.IntFramedLink.ofPeriodOne G b).toSphere →
        F.IsKirbyEquivalent G)
    (r : ℕ) (a : ℂˣ) (hr : r = 1 ∨ (2 ≤ r ∧ IsPrimitiveRoot (a : ℂ) (4 * r))) :
    (2 ≤ r →
      (∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        (∃! s : ℂ, IsLinkSum r (-a) L s) ∧
          ∀ s : ℂ, IsLinkSum r (-a) L s → s ∈ Subring.closure {(a : ℂ), ((a⁻¹ : ℂˣ) : ℂ)}) ∧
      ∀ (L₀ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
        (U : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
        Kirby.IsStabilization L₀ U → ∀ s : ℂ, IsLinkSum r (-a) U s → s ≠ 0) ∧
    (∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        (∃! t : ℂ, IsLinkValue r (-a) L t) ∧
          ∀ t : ℂ, IsLinkValue r (-a) L t → t ∈ Subfield.closure {(a : ℂ)}) ∧
    (∀ (m n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        Kirby.Equivalent L L' →
          ∀ t t' : ℂ, IsLinkValue r (-a) L t → IsLinkValue r (-a) L' t' → t = t') ∧
    (∀ (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier],
        (∃! t : ℂ, IsValue r (-a) M.carrier M.orientation t) ∧
        (∀ (M' : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M'.carrier],
          M.orientation.Diffeomorphic M'.orientation →
            ∀ t t' : ℂ, IsValue r (-a) M.carrier M.orientation t →
              IsValue r (-a) M'.carrier M'.orientation t' → t = t') ∧
        (Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier →
          ∀ a' : ℂˣ, IsPrimitiveRoot (a' : ℂ) (4 * r) → a' ^ 4 = a ^ 4 →
            ∀ t t' : ℂ, IsValue r (-a) M.carrier M.orientation t →
              IsValue r (-a') M.carrier M.orientation t' → t = t')) := by
  have h1 : 1 ≤ r := by omega
  have hclA : ∀ t : ℂ, t ∈ Subfield.closure {((-a : ℂˣ) : ℂ)} → t ∈ Subfield.closure {(a : ℂ)} :=
    fun t ht => Subfield.closure_le.2 (by
      rintro x rfl
      rw [Units.val_neg]
      exact neg_mem (Subfield.subset_closure rfl)) ht
  refine ⟨fun h2 => ⟨fun n L => ⟨existsUnique_isLinkSum h2, fun s hs => ?_⟩,
      fun L₀ U hU s hs => hs.ne_zero_of_isStabilization h2
        (hr.resolve_left (by omega)).2 hU⟩,
    fun n L => ⟨existsUnique_isLinkValue h1, fun t ht => hclA t ht.mem_closure⟩,
    fun m n L L' hK t t' ht ht' => ?_, fun M _ => ⟨existsUnique_isValue hr M,
      fun M' _ ⟨Φ, hΦ⟩ t t' ht ht' => ht.eq_of_areOrientedHomeomorphic hr ht'
        ⟨Φ.toHomeomorph, isTopologicallyOrientationPreserving_of_mdifferentiable
          (Φ.mdifferentiable (by simp)) ((M.orientation.preserves_toOther_iff _ Φ).2 hΦ)⟩,
      fun hM a' ha' h4 t t' ht ht' => ht.eq_of_pow_four_eq hr ha' h4 hM ht'⟩⟩
  · refine Subring.closure_le.2 ?_ hs.mem_closure
    intro x hx
    rcases hx with rfl | rfl
    · rw [Units.val_neg]
      exact neg_mem (Subring.subset_closure (Set.mem_insert _ _))
    · rw [inv_neg, Units.val_neg]
      exact neg_mem (Subring.subset_closure (Set.mem_insert_of_mem _ rfl))
  · rcases hr with rfl | ⟨h2, ha⟩
    · rw [isLinkValue_one_iff.1 ht, isLinkValue_one_iff.1 ht']
    obtain ⟨F, e, hF⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne L
    obtain ⟨G, e', hG⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne L'
    have hv := ((hK.isKirbyEquivalent_of_bridge toOther e e' hF hG).hasSameWRTValues r h1 a ha
      t).1 (ht.isWRTValue h2 hF)
    obtain ⟨D, hD⟩ := G.exists_representsFramed
    rw [(hD.isWRTValue_iff _ _ _).1 hv, (hD.isWRTValue_iff _ _ _).1 (ht'.isWRTValue h2 hG)]

end WRT

end
