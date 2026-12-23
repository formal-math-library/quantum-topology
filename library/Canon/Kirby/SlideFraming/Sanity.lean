import Canon.Kirby.BandSum.Sanity
import Canon.Kirby.HandleSlide.Sanity
import Canon.Kirby.SlideFraming
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tests of the framings after a handle slide

The values on the Hopf link and its reorientation, the agreement with the handle slide of the
library, and the congruence of linking matrices that a slide makes.  The slid component of the
source, a band sum with the push-off along the framing, has its framing computed from the band sum
itself: pushed off itself it links itself as often as `slideFraming` says.
-/

section

open scoped Manifold
open Metric (sphere)

noncomputable section

namespace Kirby.SlideFramingSanity

variable {m : ℕ}

/-- In the Hopf link with framings `k`, `a` the second circle gets the framing `a + k + 2`. -/
theorem slideFraming_complexHopf (a k : ℤ) :
    slideFraming ⟨complexHopf, ![k, a]⟩ 1 0 = ![k, a + k + 2] := by
  funext l
  revert l
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp [slideFraming]
  · simp [slideFraming, sphereLinkingNumber_complexHopf']

/-- The first circle, slid over the second, changes instead. -/
theorem slideFraming_complexHopf' (a k : ℤ) :
    slideFraming ⟨complexHopf, ![k, a]⟩ 0 1 = ![k + a + 2, a] := by
  funext l
  revert l
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp [slideFraming, sphereLinkingNumber_complexHopf]
  · simp [slideFraming]

/-- With one circle reversed the sign of the linking term changes. -/
theorem slideFraming_reorient (a k : ℤ) :
    slideFraming ⟨complexHopf.reorient ![true, false], ![k, a]⟩ 1 0 1 = a + k - 2 := by
  simp [slideFraming, Knot.Link.sphereLinkingNumber_reorient, sphereLinkingNumber_complexHopf']
  ring

/-- No component is slid over itself: all framings stay as they are. -/
theorem slideFraming_self
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (i : Fin m) :
    slideFraming L i i = L.framing :=
  if_pos rfl

/-- These are the framings of the handle slide of the Hopf link. -/
theorem isHandleSlideAt_slideFraming (a k : ℤ) :
    IsHandleSlideAt (Equiv.refl (Fin 2)) 1 0 ⟨complexHopf, ![k, a]⟩
      ⟨hopfSlide k, slideFraming ⟨complexHopf, ![k, a]⟩ 1 0⟩ := by
  rw [slideFraming_complexHopf]
  exact isHandleSlideAt_hopfSlide a k

/-- They are the framings of every handle slide whose band respects the given orientations. -/
theorem framing_eq_of_codirected {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {e : Fin m ≃ Fin n} {i j : Fin m} (hij : i ≠ j)
    (hk : ∀ k, k ≠ i → L'.framing (e k) = L.framing k)
    (hi : L'.framing (e i) = L.framing i + L.framing j +
      2 * (L.toLink.reorient fun _ => false).sphereLinkingNumber i j) :
    L'.framing ∘ e = slideFraming L i j := by
  funext k
  rcases eq_or_ne k i with rfl | hne
  · simp [slideFraming, hi, hij]
  · simp [slideFraming, hk k hne, Function.update_of_ne hne, hij]

/-- **The framing of the band sum is derived, not prescribed.**  Let the tube `T` push `L_i` and
`L_j` off along their framings.  The band sum `K` of `L_i` and the push-off of `L_j`, which runs
along both in their directions, links the band sum `K'` of push-offs of the two components, that
is `K` pushed off itself, as often as `slideFraming` says. -/
theorem slideFraming_eq_linkingNumber_bandSum
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (T : Knot.Tube L.toLink) {i j : Fin m} (hij : i ≠ j)
    (hi : (T.corePair i).sphereLinkingNumber 0 1 = L.framing i)
    (hj : (T.corePair j).sphereLinkingNumber 0 1 = L.framing j)
    {b b' : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 1)
    {P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h : IsBandSum b (L.toLink.component i) (T.parallel j) (P.component 0))
    (h' : IsBandSum b' (T.pushOff i w) (T.pushOff j z) (P.component 1))
    (hd₁ : ∀ s t, P 0 s = L.toLink i t → ∃ c : ℝ, 0 < c ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P 0) s (1 : ℝ) = c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toLink i) t (1 : ℝ))
    (hd₂ : ∀ s t, P 0 s = T.parallel j 0 t → ∃ c : ℝ, 0 < c ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P 0) s (1 : ℝ) =
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (T.parallel j 0) t (1 : ℝ))
    (hd₁' : ∀ s t, P 1 s = T.pushOff i w 0 t → ∃ c : ℝ, 0 < c ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P 1) s (1 : ℝ) =
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (T.pushOff i w 0) t (1 : ℝ))
    (hd₂' : ∀ s t, P 1 s = T.pushOff j z 0 t → ∃ c : ℝ, 0 < c ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P 1) s (1 : ℝ) =
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (T.pushOff j z 0) t (1 : ℝ))
    (hPb : ∀ u, P 1 u ∉ b '' Set.Icc 0 1)
    (hb'i : ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, b' p ∉ (L.toLink.component i).carrier)
    (hb'j : ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, b' p ∉ (T.parallel j).carrier) :
    slideFraming L i j i = P.sphereLinkingNumber 0 1 := by
  rw [h.sphereLinkingNumber_pushOff_eq_framing T hij hi hj hw hz h' hd₁ hd₂ hd₁' hd₂' hPb hb'i hb'j]
  simp [slideFraming, hij]

/-- So it is for the slid circle of the Hopf link: the component `0` of `hopfSlidePair k` is the
band sum, the component `1` its push-off. -/
theorem slideFraming_eq_linkingNumber_hopfSlidePair (k : ℤ) :
    IsBandSum (hopfBand k) (complexHopf.component 1) ((hopfTube k).parallel 0)
        ((hopfSlidePair k).component 0) ∧
      slideFraming ⟨complexHopf, ![k, 0]⟩ 1 0 1 = (hopfSlidePair k).sphereLinkingNumber 0 1 := by
  obtain ⟨h, -, -, -, -, hl⟩ := sphereLinkingNumber_hopfSlidePair k
  refine ⟨h, ?_⟩
  rw [hl, slideFraming_complexHopf]
  simp

/-- **Every handle slide has these framings**, the components of `L` oriented so that the band sum
respects them. -/
theorem framing_eq_of_isHandleSlideAt {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {e : Fin m ≃ Fin n} {i j : Fin m} (h : IsHandleSlideAt e i j L L') :
    ∃ ε : Fin m → Bool, L'.framing ∘ e = slideFraming ⟨L.toLink.reorient ε, L.framing⟩ i j := by
  obtain ⟨hij, hk, ε, -, -, -, -, -, -, -, -, hi⟩ := h
  refine ⟨ε, funext fun k => ?_⟩
  rcases eq_or_ne k i with rfl | hne
  · simp [slideFraming, hi, hij]
  · simp [slideFraming, (hk k hne).2, Function.update_of_ne hne, hij]

/-- The determinant of the linking matrix of the two components is kept when the slid component
links the other `lk + n_j` times. -/
theorem det_two (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) :
    let l := L.toLink.sphereLinkingNumber 0 1
    Matrix.det !![slideFraming L 0 1 0, l + L.framing 1;
        l + L.framing 1, slideFraming L 0 1 1] =
      Matrix.det !![L.framing 0, l; l, L.framing 1] := by
  simp only [slideFraming, if_neg (by decide : (0 : Fin 2) ≠ 1), Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Matrix.det_fin_two_of]
  ring

end Kirby.SlideFramingSanity

end

end
