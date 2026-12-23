/-
The cables of blackboard diagrams of isotopic framed links are joined by Reidemeister moves.
-/
import Canon.Diagram.BlackboardDiagram
import Canon.Lemmas.Diagram.CableFamilyLink
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Knot.PushoffFamily
import Canon.Lemmas.Reidemeister.Assembly

/-!
# Cables of blackboard diagrams

Let a code be a diagram of a framed link with the blackboard framing and give the component `i`
of the link `n i` copies.  The cable of the code, directed along it, is a diagram of the link of
the push-offs along the framing.  Isotopic framed links have isotopic push-offs, so by
Reidemeister's theorem the cables of their blackboard diagrams are joined by moves.

## Main results

* `Diagram.PD.planarChain_cable_of_isotopic`: this chain of moves.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PD

/-- The cable of a blackboard diagram of `L` is a diagram of the push-offs of a framed link
isotopic to `L`, for every small step. -/
theorem IsBlackboardDiagramOf.exists_isDiagramOf_pushoffFamily {k M : ℕ}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} {P : PD} {o : P.Orientation}
    {e : P.Component ≃ Fin k} (hP : P.IsBlackboardDiagramOf o L e) (n : Fin k → ℕ)
    {oE : (P.cable fun c => n (e c)).Orientation}
    (hoE : ∀ x, oE.out x = o.out ((P.cableTriple (fun c => n (e c)) x.1).1, x.2))
    (own : Fin M → Fin k) (num : Fin M → ℕ) (hnum : ∀ a, num a < n (own a))
    (hex : ∀ i j, j < n i → ∃ a, own a = i ∧ num a = j)
    (hinj : ∀ a b, own a = own b → num a = num b → a = b) :
    ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k, L.IsotopicB K ∧
      ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
        ∀ C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) M,
          (∀ a t, C a t = K.toFun (own a) t + (ε * ((num a : ℝ) + 1)) • K.framing (own a) t) →
          (P.cable fun c => n (e c)).IsDiagramOf oE C := by
  obtain ⟨K, D, comp, par, hLK, hD, hP, he⟩ := hP
  obtain ⟨ε₀, hε₀, h⟩ := hP.exists_pos_presents_cable he hD.1 (fun c => n (e c)) hoE
  refine ⟨horizontalFramed K.toLink hD.1.deriv_horizontal,
    hLK.trans (hD.1.isotopic_horizontalFramed hD.2), ε₀ / ((Finset.univ.sup n : ℕ) + 1),
    by positivity, fun ε hε hle C hC => ?_⟩
  obtain ⟨Dk, hpres, hproj, -⟩ := h own num (fun a => ε * ((num a : ℝ) + 1))
    (fun a => by simpa using hnum a) (fun i j hj => hex i j (by simpa using hj)) hinj
    (fun a => Knot.FramedLink.abs_step_mul_num_le hε hle
      ((hnum a).trans_le (Finset.le_sup (Finset.mem_univ (own a)))))
    (fun a b _ hlt => mul_lt_mul_of_pos_left
      (add_lt_add_left (Nat.cast_lt.2 hlt) 1) hε) C hC
  exact hpres.isDiagramOf hproj

/-- **Cables of blackboard diagrams of isotopic framed links.**  The cables with `n i` copies of
the component `i`, each directed along its component, are joined by relabellings and oriented
Reidemeister moves through planar codes. -/
theorem planarChain_cable_of_isotopic {k : ℕ}
    {L L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} (hL : L.IsotopicB L') {P P' : PD}
    {o : P.Orientation} {o' : P'.Orientation} {e : P.Component ≃ Fin k}
    {e' : P'.Component ≃ Fin k} (hP : P.IsBlackboardDiagramOf o L e)
    (hP' : P'.IsBlackboardDiagramOf o' L' e') (n : Fin k → ℕ)
    {oE : (P.cable fun c => n (e c)).Orientation}
    {oE' : (P'.cable fun c => n (e' c)).Orientation}
    (hoE : ∀ x, oE.out x = o.out ((P.cableTriple (fun c => n (e c)) x.1).1, x.2))
    (hoE' : ∀ x, oE'.out x = o'.out ((P'.cableTriple (fun c => n (e' c)) x.1).1, x.2)) :
    PlanarChain ⟨P.cable fun c => n (e c), oE⟩ ⟨P'.cable fun c => n (e' c), oE'⟩ := by
  -- the copy with the number `a` in the total order is the copy `num a` of `own a`
  obtain ⟨own, num, hnum, hex, hinj⟩ :
      ∃ (own : Fin (∑ i, n i) → Fin k) (num : Fin (∑ i, n i) → ℕ), (∀ a, num a < n (own a)) ∧
        (∀ i j, j < n i → ∃ a, own a = i ∧ num a = j) ∧
        ∀ a b, own a = own b → num a = num b → a = b := by
    have hext : ∀ u v : Σ i, Fin (n i), u.1 = v.1 → (u.2 : ℕ) = v.2 → u = v := by
      rintro ⟨i, p⟩ ⟨i', p'⟩ (rfl : i = i') h
      exact congrArg _ (Fin.ext h)
    refine ⟨fun a => (finSigmaFinEquiv.symm a).1, fun a => ((finSigmaFinEquiv.symm a).2 : ℕ),
      fun a => (finSigmaFinEquiv.symm a).2.isLt,
      fun i j hj => ⟨finSigmaFinEquiv ⟨i, j, hj⟩, ?_, ?_⟩,
      fun a b h1 h2 => finSigmaFinEquiv.symm.injective (hext _ _ h1 h2)⟩
    · simp
    · beta_reduce
      rw [Equiv.symm_apply_apply]
  obtain ⟨K, hK, ε₁, hε₁, h1⟩ :=
    hP.exists_isDiagramOf_pushoffFamily n hoE own num hnum hex hinj
  obtain ⟨K', hK', ε₂, hε₂, h2⟩ :=
    hP'.exists_isDiagramOf_pushoffFamily n hoE' own num hnum hex hinj
  obtain ⟨ε₃, hε₃, h3⟩ := K.exists_pos_pushoffFamily own num hinj
  obtain ⟨ε₄, hε₄, h4⟩ := K'.exists_pos_pushoffFamily own num hinj
  obtain ⟨ε₅, hε₅, h5⟩ :=
    ((hK.symm.trans hL).trans hK').exists_pos_isotopic_pushoffFamily own num hinj
  obtain ⟨ε, hε, h₁, h₂, h₃, h₄, h₅⟩ :
      ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ ∧ ε ≤ ε₅ :=
    ⟨min ε₁ (min ε₂ (min ε₃ (min ε₄ ε₅))), by positivity, by simp, by simp, by simp, by simp,
      by simp⟩
  obtain ⟨C, hC⟩ := h3 ε hε h₃
  obtain ⟨C', hC'⟩ := h4 ε hε h₄
  exact (h1 ε hε h₁ C hC).planarChain
    ((h2 ε hε h₂ C' hC').of_isotopic (h5 ε hε h₅ C C' hC hC').symm)

end PD

end Diagram
