/-
The strands of a framed link in a ball, before and after an injective map.
-/
import Canon.Skein.FibreClause

/-!
# The fibre clause and injective maps

In a ball which a framed link crosses in two strands, the fibre clause of `Canon.Skein.FibreClause`
says that the strands run lengthwise along the annuli of the link.  An injective map of the
surrounding space, such as a homeomorphism or the inclusion of an open subset, keeps it.

* `ComplementaryLemmas.fibreClause_iff_of_injective`: the clause holds after an injective map exactly when
  it holds before.
-/

open Set Topology

namespace ComplementaryLemmas

open Canon.Skein

/-- Let `j` be an injective map, and let a framed link and a ball be given before and after `j`.
The part of the link in the ball consists of two pieces of annuli which run from end to end of the
given bands before `j` exactly when it does so after `j`. -/
theorem fibreClause_iff_of_injective {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {b : Set M} {b' : Set N} {j : M → N} (hj : Function.Injective j) (L : FramedLink M b)
    {f : C(Fin L.n × Circle × unitInterval, N)} (hf : ∀ x, f x = j (L.toFun x))
    {h₁ : IsEmbedding f} {h₂ : ∀ x, f x ∉ b'}
    {h₃ : ∃ T : C(Fin L.n × Circle × unitInterval × TrackInterval, N), IsEmbedding T ∧
      ∀ x (u : TrackInterval), (u : ℝ) = 0 → T (x.1, x.2.1, x.2.2, u) = f x}
    {β : C(StandardBall, M)} {β' : C(StandardBall, N)} (hβ : ∀ p, β' p = j (β p))
    {S₁ E₁ E₁' S₂ E₂ E₂' : Set StandardBall} :
    (FramedLink.mk L.n f h₁ h₂ h₃).FibreClause β' S₁ E₁ E₁' S₂ E₂ E₂' ↔
      L.FibreClause β S₁ E₁ E₁' S₂ E₂ E₂' := by
  have hp : f ⁻¹' range β' = L.toFun ⁻¹' range β := by
    ext x
    simp only [mem_preimage, mem_range, hf, hβ, hj.eq_iff]
  have hi : ∀ (A : Set (Fin L.n × Circle × unitInterval)) (S : Set StandardBall),
      f '' A = β' '' S ↔ L.toFun '' A = β '' S := fun A S => by
    have h1 : f '' A = j '' (L.toFun '' A) := by
      rw [image_image]
      exact image_congr fun x _ => hf x
    have h2 : β' '' S = j '' (β '' S) := by
      rw [image_image]
      exact image_congr fun p _ => hβ p
    rw [h1, h2, hj.image_injective.eq_iff]
  simp only [FramedLink.FibreClause, FramedLink.BandOnto, hp, hi]

end ComplementaryLemmas
