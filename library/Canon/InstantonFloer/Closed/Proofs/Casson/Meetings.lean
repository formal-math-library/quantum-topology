/-
The Euler characteristic from the meetings of two handlebodies.
-/
import Canon.Bridge.Proofs.Casson.Transfer
import Canon.InstantonFloer.Closed.Proofs.Casson.Count
import Canon.Other.Proofs.Manifold.Casson.Heegaard.Proofs

/-!
# The Euler characteristic from a Heegaard splitting

Let the irreducible classes of a perturbation be the classes of the meetings of the two
handlebodies after a map of the surface tuples, and let the parity of one more than the grading of a class be the
local sign of its meeting times the sign of the homology matrix and that of the genus.  Then the
Euler characteristic is twice Casson's invariant.

## Main results

* `FarTopology.InstantonClosed.two_mul_cassonInvariant_eq`: Casson's count, for every invariant.
* `FarTopology.InstantonClosed.sum_eq_mul_of_meetings`: the classes count the meetings.
* `FarTopology.InstantonClosed.eulerChar_of_meetings`: the Euler characteristic.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed Canon.CassonHeegaard

/-- Twice Casson's invariant is the count at any marking and any isotopy, up to the genus sign. -/
theorem two_mul_cassonInvariant_eq
    {lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M],
      Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ}
    (hlam : Casson.IsCassonInvariant lam) {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {g : ℕ} {U V : Set (Canon.OrientedHomologySphere.ofData M o hM).carrier}
    (mk : Canon.HeegaardMarking (Canon.OrientedHomologySphere.ofData M o hM).orientation g U V)
    {Φ : ℝ → (Fin g × Fin 2 → Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      Fin g × Fin 2 → Matrix.specialUnitaryGroup (Fin 2) ℂ} {n : ℤ}
    (hn : HasIntersectionNumber mk.leftWord mk.rightWord Φ n) :
    2 * lam M o hM = (-1) ^ g * n := by
  obtain ⟨⟨f, hf, -⟩, h⟩ := Canon.cassonInvariant_heegaard_proved
  obtain ⟨-, hval⟩ := h f hf _ g U V mk.splitting
  obtain ⟨-, -, -, -, hcount⟩ := hval mk
  rw [hlam.eq_toOurs hf]
  exact hcount Φ n hn.2.1 hn

variable {g : ℕ} {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}
  {F : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}
  {R : Finset (SUTwoTuple (Fin g) × SUTwoTuple (Fin g))}
  {s : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) → ℤ}
  (hR : ∀ p ∈ R, IsIrreducibleTuple p.1 ∧ IsIrreducibleTuple p.2 ∧
    HasLocalSign (F ∘ restriction wU) (restriction wV) p.1 p.2 (s p))
  (hall : ∀ u v, IsIrreducibleTuple u → IsIrreducibleTuple v →
    F (restriction wU u) = restriction wV v →
      ∃! p, p ∈ R ∧ ∃ k, conjugate k p.1 = u ∧ conjugate k p.2 = v)

include hR hall in
/-- **The classes count the meetings**: members lying over meetings of the two handlebodies, one
over each class of meetings, with the local signs times one factor as weights, have that factor
times the sum of the signs as total weight. -/
theorem sum_eq_mul_of_meetings {α : Type*} [Fintype α]
    (rep : α → SUTwoTuple (Fin g) × SUTwoTuple (Fin g))
    (hmeet : ∀ a, IsIrreducibleTuple (rep a).1 ∧ IsIrreducibleTuple (rep a).2 ∧
      F (restriction wU (rep a).1) = restriction wV (rep a).2)
    (honly : ∀ u v, IsIrreducibleTuple u → IsIrreducibleTuple v →
      F (restriction wU u) = restriction wV v →
        ∃! a, ∃ k, conjugate k u = (rep a).1 ∧ conjugate k v = (rep a).2)
    {w : α → ℤ} {κ : ℤ}
    (hw : ∀ a u v k, conjugate k u = (rep a).1 → conjugate k v = (rep a).2 → ∀ t,
      HasLocalSign (F ∘ restriction wU) (restriction wV) u v t → w a = κ * t) :
    ∑ a, w a = κ * ∑ p ∈ R, s p := by
  have h : ∀ p ∈ R, ∃! a, ∃ k, conjugate k p.1 = (rep a).1 ∧ conjugate k p.2 = (rep a).2 :=
    fun p hp => honly _ _ (hR p hp).1 (hR p hp).2.1 (hR p hp).2.2.1
  choose φ hφ huniq using h
  rw [Finset.mul_sum]
  refine (Finset.sum_bij φ (fun _ _ => Finset.mem_univ _) (fun p hp p' hp' he => ?_)
    (fun a _ => ?_) fun p hp => ?_).symm
  · obtain ⟨a₀, -, hu⟩ := hall _ _ (hmeet (φ p hp)).1 (hmeet (φ p hp)).2.1 (hmeet (φ p hp)).2.2
    exact (hu p ⟨hp, hφ p hp⟩).trans (hu p' ⟨hp', he ▸ hφ p' hp'⟩).symm
  · obtain ⟨p, ⟨hp, hk⟩, -⟩ := hall _ _ (hmeet a).1 (hmeet a).2.1 (hmeet a).2.2
    exact ⟨p, hp, (huniq p hp a hk).symm⟩
  · obtain ⟨k, h1, h2⟩ := hφ p hp
    exact (hw _ _ _ k h1 h2 _ (hR p hp).2.2).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}

include hR hall in
/-- **The Euler characteristic from the meetings.** -/
theorem eulerChar_of_meetings (d : OrientationData P π)
    [Fintype (IrreducibleCriticalClass P π)] {dg : IrreducibleCriticalClass P π → ZMod 8}
    (hdg : ∀ a, HasDegree a (dg a))
    (hd : ∀ j, (degreePart d (j + 1)).map (differential d) ≤ degreePart d j)
    (hsq : differential d ∘ₗ differential d = 0)
    (rep : IrreducibleCriticalClass P π → SUTwoTuple (Fin g) × SUTwoTuple (Fin g))
    (hmeet : ∀ a, IsIrreducibleTuple (rep a).1 ∧ IsIrreducibleTuple (rep a).2 ∧
      F (restriction wU (rep a).1) = restriction wV (rep a).2)
    (honly : ∀ u v, IsIrreducibleTuple u → IsIrreducibleTuple v →
      F (restriction wU u) = restriction wV v →
        ∃! a, ∃ k, conjugate k u = (rep a).1 ∧ conjugate k v = (rep a).2)
    (hsign : ∀ a u v k, conjugate k u = (rep a).1 → conjugate k v = (rep a).2 → ∀ t,
      HasLocalSign (F ∘ restriction wU) (restriction wV) u v t →
        (-1) ^ ((dg a).val + 1) = (-1) ^ g * (homologyMatrix wU wV).det.sign * t)
    {n : ℤ} (hn : n = (homologyMatrix wU wV).det.sign * ∑ p ∈ R, s p) :
    (∀ j, Module.Finite ℤ (gradedHomology d (j + 3))) ∧
      ∑ j : ZMod 8, (-1) ^ j.val * (finrank ℤ (gradedHomology d (j + 3)) : ℤ) = (-1) ^ g * n := by
  obtain ⟨hfin, hsum⟩ := sum_neg_one_pow_finrank_gradedHomology d hdg hd hsq
  refine ⟨hfin, hsum.trans ((sum_eq_mul_of_meetings hR hall rep hmeet honly hsign).trans ?_)⟩
  rw [hn, mul_assoc]

end FarTopology.InstantonClosed

end
