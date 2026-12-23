/-
The relative intersection number of two surfaces which are graphs of braids near their punctures.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Pushed
import Canon.Lemmas.EmbeddedContact.Adjunction.PushedEnds
import Canon.Lemmas.EmbeddedContact.Ends.ReversedLoops
import Canon.Lemmas.EmbeddedContact.Index.FramedFlow
import Canon.Lemmas.GaugeAnalysis.CompatibleStructure

/-!
# Relative intersection numbers and linking numbers

Near the punctures two surfaces in a symplectisation may be graphs of closed braids about the closed
orbits there.  If their strands are distinct, then the surfaces do not meet near the punctures, and
their relative intersection number is their intersection number less the linking numbers of the
braids at the positive ends plus those at the negative ends.

## Main definitions

* `EmbeddedContact.HasLinkingNumber σ a a' g g' l`: two braids have the linking number `l`.

## Main results

* `EmbeddedContact.exists_isDirectedTube`: coordinates near an orbit with a given direction.
* `EmbeddedContact.hasRelativeIntersection_iff_of_isBraidEnd`: the relative intersection number.
-/

open Complex Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- The closed braids `g` and `g'` with `a` and `a'` strands about an orbit have the *linking
number* `l` far out at the end `σ` of the line: once round the orbit the differences of their
strands turn `l` times round the origin. -/
def HasLinkingNumber (σ : ℤˣ) (a a' : ℕ) (g g' : ℂ → ℂ) (l : ℤ) : Prop :=
  ∀ᶠ x : ℝ in atTop, Ends.HasWinding (fun θ => ∏ i : Fin a, ∏ k : Fin a',
    (g (x + ((σ : ℤ) * θ + i) * I) - g' (x + ((σ : ℤ) * θ + k) * I))) 1 l

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {γ : ℝ → M} {T : ℝ}
  {Ψ : ℝ × ℂ → M} {u v : Parametrisation M} {z : u.Domain} {z' : v.Domain} {σ : ℤˣ} {a a' : ℕ}
  {x₀ x₁ : ℝ} {R : ℂ → u.Domain} {R' : ℂ → v.Domain} {g g' : ℂ → ℂ} {l : ℤ}

/-- **Coordinates near a closed orbit** which have a given direction across it. -/
theorem exists_isDirectedTube [CompactSpace M] [T2Space M] (hα : IsContactForm o α) {P : ℝ → M → M}
    (hP : IsMotion P ψ) (hγ : IsReebOrbit α γ T) (hψ : IsFrameOn α ψ (range γ)) :
    ∃ Ψ, IsDirectedTube α ψ γ T Ψ := by
  obtain ⟨J, hJ⟩ := GaugeAnalysis.exists_isCompatibleStructure hα
  obtain ⟨Ψ, hΨ, -, h⟩ := exists_isOrbitTube hα hJ hP hγ hψ
  refine ⟨Ψ, hΨ, hγ, fun θ => ⟨1, one_pos, ?_⟩⟩
  have hθ : γ (T * θ) ∈ range γ := mem_range_self _
  have h1 := h θ _ (apply_frameVector hα hJ hψ hθ 1)
  rw [frameCoord_frameVector hα hJ hψ hθ] at h1
  let a : EuclideanSpace ℝ (Fin 3) := ψ (γ (T * θ))
  let b : EuclideanSpace ℝ (Fin 3) := J (γ (T * θ)) (ψ (γ (T * θ)))
  have h2 : (1 : ℂ).re • a + (1 : ℂ).im • b = (1 : ℝ) • a := by simp
  exact h1.trans h2

/-- **Ends and linking numbers**: two ends at one orbit meet, when one of them is pushed off the
orbit, as often as their braids are linked, with the sign changed at the positive end. -/
theorem IsBraidEnd.hasEndNumber_of_hasLinkingNumber [T2Space M] [T2Space u.Domain]
    [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω u.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hα : IsContactForm o α) (hΨ : IsDirectedTube α ψ γ T Ψ)
    (hG : IsBraidEnd T Ψ σ u.map z a x₀ R g) (hG' : IsBraidEnd T Ψ σ v.map z' a' x₁ R' g')
    (hl : HasLinkingNumber σ a a' g g' l) : HasEndNumber α ψ u v z z' (-(σ * l)) := by
  refine hG.hasEndNumber hα hΨ hG' (hl.mono fun x hx => ?_)
  let F (b : ℂ) : ℂ := ∏ q : Fin a × Fin a', strandDifference g g' 0 (q.1, q.2) b
  have h1 : (fun θ : ℝ => ∏ i : Fin a, ∏ k : Fin a', (g (x + ((σ : ℤ) * θ + i) * I) -
      g' (x + ((σ : ℤ) * θ + k) * I))) = fun θ : ℝ => F (x + ((σ : ℤ) * θ : ℝ) * I) := by
    ext θ
    rw [show F _ = _ from Fintype.prod_prod_type _]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun k _ => ?_
    simp [strandDifference, add_mul, add_assoc]
  rw [h1] at hx
  obtain rfl | rfl := Int.units_eq_one_or σ
  · simpa using hx
  · have h2 : Function.Periodic F I :=
      periodic_prod_strandDifference hG.periodic hG'.periodic 0
    have h3 := Ends.HasWinding.comp_neg hx fun θ => by
      rw [← h2]
      congr 1
      push_cast
      ring
    simpa using h3

/-- **Relative intersection numbers and linking numbers**: if two framed surfaces are graphs of
braids near the punctures at one orbit and have transverse intersections, then their relative
intersection number is the number of these, with signs, less the linking numbers of the braids at
the positive ends plus those at the negative ends. -/
theorem hasRelativeIntersection_iff_of_isBraidEnd [CompactSpace M] [T2Space M]
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hu : IsFramedSurface α ψ u) (hv : IsFramedSurface α ψ v) {σ : u.Domain → ℤˣ}
    {C : u.Domain → Set M} {a : u.Domain → ℕ}
    (hσ : ∀ p ∈ u.punctures, u.IsEnd α p (σ p) (C p) (a p))
    {σ' : v.Domain → ℤˣ} {C' : v.Domain → Set M} {a' : v.Domain → ℕ}
    (hσ' : ∀ p ∈ v.punctures, v.IsEnd α p (σ' p) (C' p) (a' p)) {l : u.Domain → v.Domain → ℤ}
    (hl : ∀ p ∈ u.punctures, ∀ p' ∈ v.punctures, σ p = σ' p' → C p = C' p' →
      ∃ (γ : ℝ → M) (T : ℝ) (Ψ : ℝ × ℂ → M) (x₀ x₁ : ℝ) (R : ℂ → u.Domain) (R' : ℂ → v.Domain)
        (g g' : ℂ → ℂ), IsDirectedTube α ψ γ T Ψ ∧ IsBraidEnd T Ψ (σ p) u.map p (a p) x₀ R g ∧
          IsBraidEnd T Ψ (σ p) v.map p' (a' p') x₁ R' g' ∧
            HasLinkingNumber (σ p) (a p) (a' p') g g' (l p p'))
    (ht : TransverseOn α u.map v.map (u.interior ×ˢ v.interior)) {q : ℤ} :
    HasRelativeIntersection α ψ u v q ↔ q =
      intersectionCount α u.map v.map (u.interior ×ˢ v.interior) - ∑ p ∈ u.punctures,
        ∑ p' ∈ v.punctures with σ p = σ' p' ∧ C p = C' p', (σ p : ℤ) * l p p' := by
  classical
  have h1 {q : ℤ} (hq : HasRelativeIntersection α ψ u v q) : q =
      intersectionCount α u.map v.map (u.interior ×ˢ v.interior) - ∑ p ∈ u.punctures,
        ∑ p' ∈ v.punctures with σ p = σ' p' ∧ C p = C' p', (σ p : ℤ) * l p p' := by
    obtain ⟨hu1, hu2, hu3, hus, -⟩ := id hu
    obtain ⟨hv1, hv2, hv3, hvs, -⟩ := id hv
    obtain ⟨hZ, n, hn, hq'⟩ := hq.exists_eq_add hα he hσ hσ'
      (k := fun p p' => if σ p = σ' p' ∧ C p = C' p' then -(σ p * l p p') else 0)
      fun p hp p' hp' => ⟨fun h => by
        obtain ⟨γ, T, Ψ, x₀, x₁, R, R', g, g', hΨ, hG, hG', hg⟩ := hl p hp p' hp' h.1 h.2
        rw [if_pos h]
        exact hG.hasEndNumber_of_hasLinkingNumber hα hΨ hG' hg, fun h => if_neg h⟩
    have hΩ := u.isOpen_interior.prod v.isOpen_interior
    have hc : ContinuousOn (fun r : u.Domain × v.Domain => (u.map r.1, v.map r.2))
        (u.interior ×ˢ v.interior) :=
      (hus.continuousOn.comp continuousOn_fst fun r hr => hr.1).prodMk
        (hvs.continuousOn.comp continuousOn_snd fun r hr => hr.2)
    rw [hq', hn.unique hα he hΩ hc (hasIntersectionNumber_of_transverse hΩ hc hZ
      (fun r hr _ => ⟨?_, ?_⟩) ht)]
    · simp only [Finset.sum_filter, ← Finset.sum_neg_distrib, sub_eq_add_neg, neg_ite, neg_zero]
    · filter_upwards [u.isOpen_interior.mem_nhds hr.1] with z hz
      exact hus.contMDiffAt (u.isOpen_interior.mem_nhds hz)
    · filter_upwards [v.isOpen_interior.mem_nhds hr.2] with z hz
      exact hvs.contMDiffAt (v.isOpen_interior.mem_nhds hz)
  refine ⟨h1, fun h => ?_⟩
  obtain ⟨q', hq'⟩ := exists_hasRelativeIntersection hα he hψ hu hv
  exact (h.trans (h1 hq').symm) ▸ hq'

end EmbeddedContact
