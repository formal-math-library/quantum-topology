/-
The shifts of the edge maps of the cube.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.EdgeTerm
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Periodic
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.PeriodicRank

/-!
# Edge maps are homogeneous and the sides of a square have one shift

In a code with one strip the two resolutions have different ranks of periodic domains.  All terms
from the torsion class of one to that of the other then change the degree by one number.  In a
code with two strips whose vertex on both second arcs has no periodic domain and whose middle
vertices have some, the changes along the two sides of the square have the same sum.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Section 6.

## Main results

* `FloerAnalysis.Gadget.IsStrip.degree_eq_of_countMatrix`: one shift on an edge.
* `FloerAnalysis.Gadget.degree_square_eq`: one shift along the sides of a square.
-/

open Finset Function HeegaardFloer Module

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ}

/-- A count of an edge of a code with one strip gives a term. -/
theorem IsStrip.exists_term {o : Fin m × ZMod 4} {L k N : ℕ} (h : IsStrip hc o P L k N)
    (hB : IsBinary hc P) {a b : Fin 1 → Fin m} (hl : a 0 = pt hc o k ∧ b 0 = pt hc o 0)
    {x y : Gen circ} (hx : ¬ InFirstArc h x) (hy : InFirstArc h y)
    (hxy : countMatrix hc P x y ≠ 0) :
    ∃ f, IsDomain edge P f x.1 y.1 ∧ excess a b f x.1 y.1 0 ^ 2 = 4 ∧
      twistedIndex hc a b f x.1 y.1 0 = 4 := by
  obtain ⟨f, hf⟩ : (indexOne hc P x.1 y.1).Nonempty := by
    refine Set.nonempty_iff_ne_empty.2 fun h0 => hxy ?_
    simp [countMatrix, h0]
  simp only [InFirstArc] at hx
  exact ⟨f, hf.1, h.excess_sq hB x.2 y.2 hf hl (isAt_point h x) (isAt_point h y) (by omega) hy,
    (twistedIndex_zero hc a b).trans hf.2.2⟩

/-- **An edge map is homogeneous**: two terms between the torsion classes of the resolutions of
one strip change the degree by one number. -/
theorem IsStrip.degree_eq_of_countMatrix {o : Fin m × ZMod 4} {L k N : ℕ}
    (h : IsStrip hc o P L k N) (hB : IsBinary hc P) {a b : Fin 1 → Fin m}
    (hl : a 0 = pt hc o k ∧ b 0 = pt hc o 0) {x x' y y' : Gen circ}
    (hx : ¬ InFirstArc h x) (hx' : ¬ InFirstArc h x') (hy : InFirstArc h y)
    (hy' : InFirstArc h y') (hxy : countMatrix hc P x y ≠ 0) (hxy' : countMatrix hc P x' y' ≠ 0)
    {δ ε : ℤ} (hs : HasDegree hc P a b (fun _ => false) x.1 x'.1 δ)
    (ht : HasDegree hc P a b (fun _ => true) y.1 y'.1 ε)
    (hsx : IsTorsion hc P a b (fun _ => false) x.1)
    (hty : IsTorsion hc P a b (fun _ => true) y.1)
    (hrank : finrank ℤ (periodicDomains edge P a b fun _ => false) ≠
      finrank ℤ (periodicDomains edge P a b fun _ => true)) : ε = δ := by
  obtain ⟨f, hf, hηf, if1⟩ := h.exists_term hB hl hx hy hxy
  obtain ⟨f', hf', hηf', if2⟩ := h.exists_term hB hl hx' hy' hxy'
  obtain ⟨s, v, hsd, hδ⟩ := hs
  obtain ⟨t, u, htd, hε⟩ := ht
  have key : twistedIndex hc a b f x.1 y.1 0 + twistedIndex hc a b t y.1 y'.1 u =
      twistedIndex hc a b s x.1 x'.1 v + twistedIndex hc a b f' x'.1 y'.1 0 := by
    rcases Ne.lt_or_gt hrank with hlt | hlt
    · obtain ⟨⟨r, c, hr, hc0⟩, hnone⟩ := exists_twist_of_finrank_lt hlt
      refine twistedIndex_eq_of_torsion_target hc hf hf' hηf hηf' hsd.1 (hsd.2 0) htd.1 (htd.2 0)
        fun q e hq => ?_
      have hη := periodic_of_target hr.1 (hr.2 0) hc0
        (fun q' e' hq' h' =>
          hnone q' e' ⟨hq', fun j => by rw [Subsingleton.elim j 0]; exact h'⟩)
        hq
      exact ⟨hη, hty.of_hasDegree ⟨t, u, htd, rfl⟩ q e
        ⟨hq, fun j => by rw [Subsingleton.elim j 0]; exact hη⟩⟩
    · obtain ⟨⟨r, c, hr, hc0⟩, hnone⟩ := exists_twist_of_finrank_lt hlt
      refine twistedIndex_eq_of_torsion_source hc hf hf' hηf hηf' hsd.1 (hsd.2 0) htd.1 (htd.2 0)
        fun q e hq => ?_
      have hη := periodic_of_source hr.1 (hr.2 0) hc0
        (fun q' e' hq' h' =>
          hnone q' e' ⟨hq', fun j => by rw [Subsingleton.elim j 0]; exact h'⟩)
        hq
      exact ⟨hη, hsx q e ⟨hq, fun j => by rw [Subsingleton.elim j 0]; exact hη⟩⟩
  linarith

variable {o : Fin 2 → Fin m × ZMod 4} {L k N : Fin 2 → ℕ}
  (h : ∀ i, IsStrip hc (o i) P (L i) (k i) (N i))
  (hdist : Injective fun i => circ ((o i).1, false))

/-- **The sides of a square have one shift**: the terms `x → y`, `y' → z` and `x' → u`,
`u' → z'`, joined in the torsion classes of the four vertices. -/
theorem degree_square_eq (hgood : IsRigidBase edge P) {a b : Fin 2 → Fin m}
    (hab : ∀ i, a i = pt hc (o i) (k i) ∧ b i = pt hc (o i) 0)
    {x x' y y' u u' z z' : Gen circ}
    (hx : cubePos h x = ![false, false]) (hx' : cubePos h x' = ![false, false])
    (hy : cubePos h y = ![true, false]) (hy' : cubePos h y' = ![true, false])
    (hu : cubePos h u = ![false, true]) (hu' : cubePos h u' = ![false, true])
    (hz : cubePos h z = ![true, true]) (hz' : cubePos h z' = ![true, true])
    (hxy : cubeMatrix h hdist x y ≠ 0) (hyz : cubeMatrix h hdist y' z ≠ 0)
    (hxu : cubeMatrix h hdist x' u ≠ 0) (huz : cubeMatrix h hdist u' z' ≠ 0)
    {δx δy δu δz : ℤ}
    (hdx : HasDegree hc P a b ![false, false] x.1 x'.1 δx)
    (hdy : HasDegree hc P a b ![true, false] y.1 y'.1 δy)
    (hdu : HasDegree hc P a b ![false, true] u.1 u'.1 δu)
    (hdz : HasDegree hc P a b ![true, true] z.1 z'.1 δz)
    (hty : IsTorsion hc P a b ![true, false] y'.1) (htu : IsTorsion hc P a b ![false, true] u'.1)
    (hzero : periodicDomains edge P a b ![false, false] = ⊥)
    (hne₁ : periodicDomains edge P a b ![true, false] ≠ ⊥)
    (hne₂ : periodicDomains edge P a b ![false, true] ≠ ⊥) :
    δy + δz = δx + δu := by
  have two : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  have two' : ∀ j : Fin 2, j = 1 ∨ j = 0 := by decide
  obtain ⟨f, vf, hf, hf0, hfsq, hfo, if1⟩ := exists_edgeTerm_of_false h hdist hgood hab
    (show (0 : Fin 2) ≠ 1 by decide) two (by rw [hx]; rfl) (by rw [hy]; rfl) (by rw [hx]; rfl)
    (by rw [hy]; rfl) hxy
  obtain ⟨g₁, vg, hg, hg1, hgsq, hgo, ig1⟩ := exists_edgeTerm_of_true h hdist hgood hab
    (show (1 : Fin 2) ≠ 0 by decide) two' (by rw [hy']; rfl) (by rw [hz]; rfl)
    (by rw [hy']; rfl) (by rw [hz]; rfl) hyz
  obtain ⟨f', vf', hf', hf'1, hf'sq, hf'o, if2⟩ := exists_edgeTerm_of_false h hdist hgood hab
    (show (1 : Fin 2) ≠ 0 by decide) two' (by rw [hx']; rfl) (by rw [hu]; rfl) (by rw [hx']; rfl)
    (by rw [hu]; rfl) hxu
  obtain ⟨g', vg', hg', hg'0, hg'sq, hg'o, ig2⟩ := exists_edgeTerm_of_true h hdist hgood hab
    (show (0 : Fin 2) ≠ 1 by decide) two (by rw [hu']; rfl) (by rw [hz']; rfl)
    (by rw [hu']; rfl) (by rw [hz']; rfl) huz
  obtain ⟨s, vs, hs, hδx⟩ := hdx
  obtain ⟨j, vj, hj, hδy⟩ := hdy
  obtain ⟨j', vj', hj', hδu⟩ := hdu
  obtain ⟨t, vt, ht, hδz⟩ := hdz
  obtain ⟨⟨r₁, c₁⟩, hr₁, hr₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne₁
  obtain ⟨⟨r₂, c₂⟩, hr₂, hr₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne₂
  have hnone : ∀ (q : Fin m × ZMod 4 → ℤ) (c : Fin 2 → ℤ), IsTwisted edge P a b q ∅ ∅ c →
      excess a b q ∅ ∅ 0 = 2 * c 0 → excess a b q ∅ ∅ 1 = 2 * c 1 → (q, c) = 0 :=
    fun q c hq h0 h1 => (Submodule.mem_bot ℤ).1 <|
      hzero ▸ (show (q, c) ∈ periodicDomains edge P a b ![false, false] from
        ⟨hq, Fin.forall_fin_two.2 ⟨h0, h1⟩⟩)
  -- a periodic domain of a middle vertex without twist at its first resolution is one of the first
  have hv₁ : c₁ 0 ≠ 0 := fun hc0 => hr₁0 <| hnone r₁ c₁ hr₁.1
    (by simp [hr₁.2 0, hc0]) (hr₁.2 1)
  have hv₂ : c₂ 1 ≠ 0 := fun hc0 => hr₂0 <| hnone r₂ c₂ hr₂.1
    (hr₂.2 0) (by simp [hr₂.2 1, hc0])
  have key := twistedIndex_square hc hf hj.1 hg ht.1 hs.1 hf' hj'.1 hg' ⟨hf0, hfsq⟩
    (hfo 1 (by decide)) (hj.2 0) (hj.2 1) (hgo 0 (by decide)) ⟨hg1, hgsq⟩ (ht.2 0) (ht.2 1)
    (hs.2 0) (hs.2 1) (hf'o 0 (by decide)) ⟨hf'1, hf'sq⟩ (hj'.2 0) (hj'.2 1) ⟨hg'0, hg'sq⟩
    (hg'o 1 (by decide)) fun q c hq =>
      periodic_of_square hc hr₁.1 hr₂.1 (hr₁.2 0) (hr₁.2 1) (hr₂.2 0) (hr₂.2 1) hv₁ hv₂
        (fun q c hq h0 h1 => congrArg Prod.snd (hnone q c hq h0 h1))
        (fun q c hq h0 h1 => hty q c ⟨hq, Fin.forall_fin_two.2 ⟨h0, h1⟩⟩)
        (fun q c hq h0 h1 => htu q c ⟨hq, Fin.forall_fin_two.2 ⟨h0, h1⟩⟩) hq
  linarith

end FloerAnalysis.Gadget
