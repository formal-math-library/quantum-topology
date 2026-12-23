/-
The strands of a link in placed windows, before and after a band.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.WindowFrame

/-!
# Strands in placed windows

A link has strands in a placed window outside a set of places if, off that set, nothing but two
antiparallel straight segments lies over the window.  Such a link is a placed band window if the
set is empty.  A band in one window keeps the strands of a second window whose meeting with the
places of the band lies over the gap between the two turns, and clears those places away.  So
bands are put in nested windows one after another.

## Main definitions

* `FarFloer.HaydenSundberg.windowCoord`, `FarFloer.HaydenSundberg.bandPlaces`.
* `FarFloer.HaydenSundberg.HasStrands`, `FarFloer.HaydenSundberg.SameOff`.

## Main results

* `FarFloer.HaydenSundberg.HasStrands.exists_isBandWindow`.
* `FarFloer.HaydenSundberg.HasStrands.after`, `FarFloer.HaydenSundberg.HasStrands.of_sameOff`.
-/

open scoped Manifold ContDiff
open TopologicalFour.BallSurfaces Set Diagram

noncomputable section

namespace FarFloer.HaydenSundberg

variable {n m : ℕ} {c c₂ z z₂ : ℝ} {e e₂ : (EuclideanSpace ℝ (Fin 2)) ≃ᵃ[ℝ]
    (EuclideanSpace ℝ (Fin 2))}

/-- The coordinates in the window of a place of the plane. -/
def windowCoord (e : (EuclideanSpace ℝ (Fin 2)) ≃ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2))) (q : ℝ × ℝ) :
    (EuclideanSpace ℝ (Fin 2)) :=
  e.symm !₂[q.1, q.2]

/-- The shadow of a point read in the window. -/
theorem vertProj_symm_windowPlacement (x : EuclideanSpace ℝ (Fin 3)) :
    vertProj ((windowPlacement e z).symm x) = windowCoord e (x 0, x 1) :=
  vertProj_pointOver _ _

/-- The first two coordinates of a point read in the window. -/
theorem symm_windowPlacement_apply (x : EuclideanSpace ℝ (Fin 3)) :
    (windowPlacement e z).symm x 0 = windowCoord e (x 0, x 1) 0 ∧
      (windowPlacement e z).symm x 1 = windowCoord e (x 0, x 1) 1 := by
  constructor <;> rw [← vertProj_symm_windowPlacement (z := z) x] <;> simp [vertProj]

/-- The part of the plane outside which the band keeps the link. -/
def bandPlaces (e : (EuclideanSpace ℝ (Fin 2)) ≃ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2))) (c : ℝ) : Set
    (ℝ × ℝ) :=
  {q | |windowCoord e q 0| ≤ c ∧ |windowCoord e q 1| ≤ 3 / 5}

/-- The places of the band are closed. -/
theorem isClosed_bandPlaces : IsClosed (bandPlaces e c) := by
  have h : Continuous (windowCoord e) :=
    (e.symm.toAffineMap.continuous_of_finiteDimensional).comp (by fun_prop)
  have hc : ∀ i, Continuous fun q : ℝ × ℝ => |windowCoord e q i| := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp h).abs
  exact (isClosed_le (hc 0) continuous_const).inter (isClosed_le (hc 1) continuous_const)

/-- The points of a placed link. -/
theorem symm_mem_carrier_iff {K L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) n}
    (hF : ∀ i t, K i t = windowPlacement e z (L i t)) (x : EuclideanSpace ℝ (Fin 3)) :
    (windowPlacement e z).symm x ∈ L.carrier ↔ x ∈ K.carrier :=
  (Knot.LinkCobordism.mem_carrier_image_link _ hF x).symm

/-- The link `K` has the two strands at the height `z` in the window that `e` places: outside
`S` nothing else lies over the window, and the strands run in opposite directions. -/
structure HasStrands (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (e : (EuclideanSpace ℝ (Fin 2)) ≃ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2))) (z c : ℝ)
    (S : Set (ℝ × ℝ)) : Prop where
  /-- The strands are apart. -/
  c_pos : 0 < c
  /-- The strands are in the square. -/
  c_lt : c < 1
  /-- Outside `S` only the strands are over the window. -/
  window : ∀ p ∈ K.carrier, |windowCoord e (p 0, p 1) 0| ≤ 1 →
    |windowCoord e (p 0, p 1) 1| ≤ 3 / 2 →
      (p 0, p 1) ∈ S ∨ (p 2 = z ∧ |windowCoord e (p 0, p 1) 0| = c)
  /-- The strands cross the window. -/
  mem : ∀ p : (EuclideanSpace ℝ (Fin 3)), |windowCoord e (p 0, p 1) 1| ≤ 3 / 2 → |windowCoord e
      (p 0, p 1) 0| = c →
    p 2 = z → p ∈ K.carrier
  /-- The directions of the strands. -/
  velocity : ∀ i θ, |windowCoord e (K i θ 0, K i θ 1) 0| = c →
    |windowCoord e (K i θ 0, K i θ 1) 1| ≤ 3 / 2 → K i θ 2 = z →
      ∃ a : ℝ, 0 < a ∧ deriv (K i) θ 2 = 0 ∧ vertProj (deriv (K i) θ) =
        a • e.linear !₂[0, 2 * windowCoord e (K i θ 0, K i θ 1) 0]

/-- The inverse placement is a placement. -/
theorem windowPlacement_symm_apply (x : EuclideanSpace ℝ (Fin 3)) :
    windowPlacement e.symm (-z) x = (windowPlacement e z).symm x := by
  show pointOver (e.symm (vertProj x)) (x 2 + -z) = pointOver (e.symm (vertProj x)) (x 2 - z)
  rw [sub_eq_add_neg]

/-- A link with strands in a window and nothing else there is a placed band window. -/
theorem HasStrands.exists_isBandWindow {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) n}
    (h : HasStrands K e z c ∅) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n, IsBandWindow L c ∧
      ∀ i t, K i t = windowPlacement e z (L i t) := by
  set L := placedLink e.symm (-z) K
  have hL : ∀ i t, L i t = (windowPlacement e z).symm (K i t) := fun i t =>
    windowPlacement_symm_apply _
  have hK : ∀ i t, K i t = windowPlacement e z (L i t) := fun i t => by
    rw [hL, (windowPlacement e z).apply_symm_apply]
  have hx : ∀ x : (EuclideanSpace ℝ (Fin 3)), ∀ p, p = windowPlacement e z x →
      windowCoord e (p 0, p 1) 0 = x 0 ∧ windowCoord e (p 0, p 1) 1 = x 1 ∧ p 2 = x 2 + z := by
    rintro x p rfl
    rw [← (symm_windowPlacement_apply (z := z) _).1, ← (symm_windowPlacement_apply (z := z) _).2,
      (windowPlacement e z).symm_apply_apply]
    exact ⟨rfl, rfl, windowPlacement_apply_two e z x⟩
  refine ⟨L, ⟨h.c_pos, h.c_lt, fun x hx' h0 h1 => ?_, fun x h1 h2 h0 => ?_,
    fun i θ h0 h1 => ?_⟩, hK⟩
  · obtain ⟨e0, e1, e2⟩ := hx x _ rfl
    have hm : windowPlacement e z x ∈ K.carrier := by
      rw [← symm_mem_carrier_iff hK, (windowPlacement e z).symm_apply_apply]
      exact hx'
    obtain ⟨g2, g0⟩ := (h.window _ hm (by rwa [e0]) (by rwa [e1])).resolve_left (notMem_empty _)
    exact ⟨by linarith, by rwa [e0] at g0⟩
  · obtain ⟨e0, e1, e2⟩ := hx x _ rfl
    have hm := h.mem (windowPlacement e z x) (by rwa [e1]) (by rwa [e0]) (by rw [e2, h2, zero_add])
    rwa [← symm_mem_carrier_iff hK, (windowPlacement e z).symm_apply_apply] at hm
  · obtain ⟨e0, e1, e2⟩ := hx (L i θ) _ (hK i θ)
    obtain ⟨g2, g0⟩ := (h.window (K i θ) (mem_iUnion.2 ⟨i, θ, rfl⟩) (by rwa [e0])
      (by rw [e1]; exact h1.le)).resolve_left (notMem_empty _)
    obtain ⟨a, ha, hd2, hd⟩ := h.velocity i θ g0 (by rw [e1]; exact h1.le) g2
    refine ⟨a, ha, ?_⟩
    have hdK : DifferentiableAt ℝ (K i) θ := ((K.contDiff i).differentiable (by simp)) θ
    have hdL : DifferentiableAt ℝ (L i) θ := ((L.contDiff i).differentiable (by simp)) θ
    have hv : vertProj (deriv (L i) θ) = e.symm.linear (vertProj (deriv (K i) θ)) := by
      have hp : DifferentiableAt ℝ (fun s => vertProj (K i s)) θ :=
        ((contDiff_vertProj_comp (K.contDiff i)).differentiable (by simp)) θ
      rw [← deriv_vertProj_comp hdL, ← deriv_vertProj_comp hdK, ← deriv_affineEquiv_comp _ hp]
      congr 1
      funext s
      rw [hL]
      exact vertProj_pointOver _ _
    have hz : deriv (L i) θ 2 = deriv (K i) θ 2 := by
      have hc : ∀ {γ : ℝ → (EuclideanSpace ℝ (Fin 3))} {t}, DifferentiableAt ℝ γ t →
          deriv (fun s => γ s 2) t = deriv γ t 2 := fun {γ t} hγ =>
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
          hγ.hasDerivAt).deriv
      rw [← hc hdL, ← hc hdK]
      have : (fun s => L i s 2) = fun s => K i s 2 - z := funext fun s => by
        rw [hK i s, windowPlacement_apply_two, add_sub_cancel_right]
      rw [this, deriv_sub_const]
    rw [hd, map_smul, e0] at hv
    refine eq_of_vertProj_eq (hv.trans ?_) (by simp [hz, hd2, point])
    rw [vertProj_smul]
    congr 1
    show e.linear.symm (e.linear _) = _
    rw [LinearEquiv.symm_apply_apply]
    ext k
    fin_cases k <;> simp [vertProj]

/-- Off the places `P` the link `K'` has the points and directions of `K`. -/
structure SameOff {m : ℕ}
    (K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (P : Set (ℝ × ℝ)) : Prop where
  /-- The points. -/
  mem_iff : ∀ p : EuclideanSpace ℝ (Fin 3), (p 0, p 1) ∉ P → (p ∈ K'.carrier ↔ p ∈ K.carrier)
  /-- The directions. -/
  direction : ∀ k s i θ, K' k s = K i θ → (K' k s 0, K' k s 1) ∉ P →
    ∃ a : ℝ, 0 < a ∧ deriv (K' k) s = a • deriv (K i) θ

/-- Changes one after the other stay in the union of their places. -/
theorem SameOff.trans {l : ℕ}
    {K'' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    {K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {P Q : Set (ℝ × ℝ)} (h : SameOff K'' K' P) (h' : SameOff K' K Q) :
    SameOff K'' K (P ∪ Q) where
  mem_iff p hp := (h.mem_iff p fun hP => hp (.inl hP)).trans (h'.mem_iff p fun hQ => hp (.inr hQ))
  direction k s i θ e hs := by
    obtain ⟨j, φ, hj⟩ := (TopologicalFour.BallSurfaces.mem_carrier_iff K').1
      ((h.mem_iff _ fun hP => hs (.inl hP)).1 (Knot.Link.apply_mem_carrier K'' k s))
    obtain ⟨a, ha, had⟩ := h.direction k s j φ hj.symm fun hP => hs (.inl hP)
    obtain ⟨b, hb, hbd⟩ := h'.direction j φ i θ (hj.trans e) (by
      rw [hj]; exact fun hQ => hs (.inr hQ))
    exact ⟨a * b, mul_pos ha hb, by rw [had, hbd, smul_smul]⟩

/-- The strands of a window clear of the changed places stay. -/
theorem HasStrands.of_sameOff
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {P S : Set (ℝ × ℝ)} (hK : SameOff K' K P) (h : HasStrands K e z c S)
    (hP : ∀ q, |windowCoord e q 0| ≤ 1 → |windowCoord e q 1| ≤ 3 / 2 → q ∉ P) :
    HasStrands K' e z c S := by
  refine ⟨h.c_pos, h.c_lt, fun p hp h0 h1 =>
      h.window p ((hK.mem_iff p (hP _ h0 h1)).1 hp) h0 h1,
    fun p h1 h0 h2 => (hK.mem_iff p (hP _ (h0.le.trans h.c_lt.le) h1)).2 (h.mem p h1 h0 h2),
    fun k s h0 h1 h2 => ?_⟩
  have hnot := hP _ (h0.le.trans h.c_lt.le) h1
  obtain ⟨i, θ, hiθ⟩ := (TopologicalFour.BallSurfaces.mem_carrier_iff K).1
    ((hK.mem_iff _ hnot).1 (Knot.Link.apply_mem_carrier K' k s))
  obtain ⟨a, ha, had⟩ := hK.direction k s i θ hiθ.symm hnot
  obtain ⟨b, hb, hb2, hbd⟩ := h.velocity i θ (by rwa [hiθ]) (by rwa [hiθ]) (by rwa [hiθ])
  refine ⟨a * b, mul_pos ha hb, by simp [had, hb2], ?_⟩
  rw [had, vertProj_smul, hbd, smul_smul, hiθ]

/-- **A band keeps the strands of a second window.**  `K'` is `K` after a band at the places
`bandPlaces e c`: the same off them, and nothing over the gap between the turns.  If the second
window meets these places over the gap only and its strands avoid them, its strands stay and
these places are cleared from its exceptions. -/
theorem HasStrands.after {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
    n} {K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {S : Set (ℝ × ℝ)}
    (hsame : ∀ p : (EuclideanSpace ℝ (Fin 3)), (p 0, p 1) ∉ bandPlaces e c →
        (p ∈ K'.carrier ↔ p ∈ K.carrier))
    (hgap : ∀ p : (EuclideanSpace ℝ (Fin 3)), p ∈ K'.carrier → |windowCoord e (p 0, p 1) 0| ≤ c →
      1 / 4 ≤ |windowCoord e (p 0, p 1) 1|)
    (hdir : ∀ k s i θ, K' k s = K i θ → (K' k s 0, K' k s 1) ∉ bandPlaces e c →
      ∃ a : ℝ, 0 < a ∧ deriv (K' k) s = a • deriv (K i) θ)
    (h : HasStrands K e₂ z₂ c₂ (bandPlaces e c ∪ S))
    (hmeet : ∀ q, |windowCoord e₂ q 0| ≤ 1 → |windowCoord e₂ q 1| ≤ 3 / 2 →
      q ∈ bandPlaces e c → |windowCoord e q 1| < 1 / 4)
    (havoid : ∀ q, |windowCoord e₂ q 0| = c₂ → |windowCoord e₂ q 1| ≤ 3 / 2 →
      q ∉ bandPlaces e c) :
    HasStrands K' e₂ z₂ c₂ S := by
  refine ⟨h.c_pos, h.c_lt, fun p hp h0 h1 => ?_,
    fun p h1 h0 h2 => (hsame p (havoid _ h0 h1)).2 (h.mem p h1 h0 h2), fun k s h0 h1 h2 => ?_⟩
  · have hnot : (p 0, p 1) ∉ bandPlaces e c := fun hb =>
      (hgap p hp hb.1).not_gt (hmeet _ h0 h1 hb)
    rcases h.window p ((hsame p hnot).1 hp) h0 h1 with (hS | hS) | hS
    exacts [absurd hS hnot, .inl hS, .inr hS]
  · have hnot := havoid _ h0 h1
    obtain ⟨i, θ, hiθ⟩ := (TopologicalFour.BallSurfaces.mem_carrier_iff K).1
      ((hsame _ hnot).1 (Knot.Link.apply_mem_carrier K' k s))
    obtain ⟨a, ha, had⟩ := hdir k s i θ hiθ.symm hnot
    obtain ⟨b, hb, hb2, hbd⟩ := h.velocity i θ (by rwa [hiθ]) (by rwa [hiθ]) (by rwa [hiθ])
    refine ⟨a * b, mul_pos ha hb, by simp [had, hb2], ?_⟩
    rw [had, vertProj_smul, hbd, smul_smul, hiθ]

end FarFloer.HaydenSundberg

end
