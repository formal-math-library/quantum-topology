/-
Skein triples of marked links with good centred parametrisations.
-/
import Canon.Bridge.Proofs.Skein.Marked.Centre
import Canon.Bridge.Proofs.Skein.Marked.EndPush
import Canon.Bridge.Proofs.Skein.Marked.EndShift
import Canon.Bridge.Proofs.Skein.Marked.SameFace
import Canon.Lemmas.Skein.CrossingChange
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# Skein triples with good centred bands

Links of a marked surface with the same points outside a compact subset of the interior are
replaced by links with the same classes and the same points in that subset whose bands are good
and end with their middle lines over the marked points, still with the same points outside it.
So every skein triple has the classes of one in the same ball with such parametrisations, in
which the crossing still consists of pieces of bands.

## Main results

* `Skein.MarkedBridge.exists_goodCentred`: the replacement.
* `Skein.MarkedBridge.exists_goodTriple`: a skein triple with good centred parametrisations.
-/

noncomputable section

open Set Function Canon Canon.Skein
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [CompactSpace F] {B : Set F}

/-- **Good centred parametrisations** with the same classes and the same points in a compact
subset of the interior, for links with the same points outside it. -/
theorem exists_goodCentred {ι : Type*} [Finite ι] (o : ManifoldOrientation (𝓡∂ 2) F)
    (hB : B.Finite) {N M : ι → ℕ} {c : ∀ i, Fin (N i) → ℝ × ℝ → F × ℝ}
    {a : ∀ i, Fin (M i) → ℝ × ℝ → F × ℝ} (h : ∀ i, IsMarkedLinkParam (𝓡∂ 2) B (c i) (a i))
    {K : Set (F × ℝ)} (hK : IsCompact K) (hKi : ∀ x ∈ K, (𝓡∂ 2).IsInteriorPoint x.1)
    (heq : ∀ i i', bandSystemSet (c i) (a i) \ K = bandSystemSet (c i') (a i') \ K) :
    ∃ a' : ∀ i, Fin (M i) → ℝ × ℝ → F × ℝ,
      (∀ i, IsGoodParam B (c i) (a' i)) ∧ (∀ i j b, (a' i j (endTime b, 0)).1 ∈ B) ∧
      (∀ i (L L' : MarkedLink (𝓡∂ 2) B), L.1 = bandSystemSet (c i) (a i) →
        L'.1 = bandSystemSet (c i) (a' i) → MarkedLinkClass.mk L = MarkedLinkClass.mk L') ∧
      (∀ i i', bandSystemSet (c i) (a' i) \ K = bandSystemSet (c i') (a' i') \ K) ∧
      (∀ i, bandSystemSet (c i) (a' i) ∩ K = bandSystemSet (c i) (a i) ∩ K) ∧
      ∀ i j, ∀ p ∈ bandRect, a i j p ∈ K → a' i j p = a i j p := by
  obtain ⟨a₁, hg₁, hc₁, heq₁, hK₁, hfix₁⟩ := exists_endPush h hK hKi heq
  obtain ⟨a₂, h₂, hlev₂, hg₂, hc₂, heq₂, hK₂, hfix₂⟩ :=
    exists_cornerShift o hB (fun i => (hg₁ i).1) hK hKi heq₁
  have hKb : Disjoint K (thickeningModel.boundary (F × ℝ)) := disjoint_left.2 fun x hx hb => by
    refine (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (hKi x hx) ?_
    exact TangleStack.mem_boundary_prod_real_iff.1 hb
  choose a₃ h₃ hset₃ hmid₃ hg₃ hfix₃ using fun i =>
    exists_centred (h₂ i) (hlev₂ i) hK.isClosed hKb
  refine ⟨a₃, fun i => ⟨h₃ i, fun j => hg₃ i j (hg₂ i j ((hg₁ i).2 j))⟩, hmid₃,
    fun i L L' hL hL' => ?_, fun i i' => by rw [hset₃, hset₃]; exact heq₂ i i',
    fun i => by rw [hset₃, hK₂, hK₁], fun i j p hp hpK => ?_⟩
  · exact (hc₁ i L ⟨_, _, _, _, _, (hg₁ i).1, rfl⟩ hL rfl).trans
      (hc₂ i _ L' rfl (hL'.trans (hset₃ i)))
  · have e₁ : a₁ i j p = a i j p := hfix₁ i j p hp (.inr hpK)
    have e₂ : a₂ i j p = a i j p := (hfix₂ i j p hp (.inl (e₁ ▸ hpK))).trans e₁
    exact (hfix₃ i j p hp (.inl (e₂ ▸ hpK))).trans e₂

/-- **A skein triple with good centred bands.**  The three links of a skein triple have the
classes of three links with good centred parametrisations which form a triple in the same ball,
the crossing still consisting of pieces of bands. -/
theorem exists_goodTriple (o : Manifold.Orientation (𝓡∂ 2) F) (hB : B.Finite)
    {Lp L0 Li : MarkedLink (𝓡∂ 2) B} (h : MarkedLink.IsSkeinTriple o Lp L0 Li) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → F × ℝ) (Lp' L0' Li' : MarkedLink (𝓡∂ 2) B),
      IsOrientedBall (thickenedOrientation o) φ ∧
      MarkedLinkClass.mk Lp = MarkedLinkClass.mk Lp' ∧
      MarkedLinkClass.mk L0 = MarkedLinkClass.mk L0' ∧
      MarkedLinkClass.mk Li = MarkedLinkClass.mk Li' ∧
      (∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ),
        IsGoodParam B c a ∧ (∀ j b, (a j (endTime b, 0)).1 ∈ B) ∧ Lp'.1 = bandSystemSet c a ∧
        (IsCrossStrip c φ overStrip ∨ IsArcCrossStrip a φ overStrip) ∧
        (IsCrossStrip c φ underStrip ∨ IsArcCrossStrip a φ underStrip)) ∧
      (∀ L ∈ [L0', Li'], ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ),
        IsGoodParam B c a ∧ (∀ j b, (a j (endTime b, 0)).1 ∈ B) ∧ L.1 = bandSystemSet c a) ∧
      Lp'.1 ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
      L0'.1 ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) ∧
      Li'.1 ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall) ∧
      Lp'.1 \ φ '' standardBall = L0'.1 \ φ '' standardBall ∧
      Lp'.1 \ φ '' standardBall = Li'.1 \ φ '' standardBall := by
  obtain ⟨φ, hφ, ⟨n, m, c, a, hP, hLp, hover, hunder⟩, hp, h0, hi, hd0, hdi⟩ := h
  set K := φ '' standardBall
  have hK : IsCompact K := isCompact_standardBall.image hφ.1.continuous
  have hKi : ∀ x ∈ K, (𝓡∂ 2).IsInteriorPoint x.1 := by
    rintro _ ⟨p, -, rfl⟩
    exact isInteriorPoint_prod_real_iff.1
      ((hφ.1.mdifferentiableAt (x := p) (by simp)).isInteriorPoint_of_surjective_mfderiv
        (hφ.bijective_mfderiv p).2 BoundarylessManifold.isInteriorPoint)
  -- parametrisations of the three links
  have hpar : ∀ k : Fin 3, ∃ (n' m' : ℕ) (c' : Fin n' → ℝ × ℝ → F × ℝ)
      (a' : Fin m' → ℝ × ℝ → F × ℝ), IsMarkedLinkParam (𝓡∂ 2) B c' a' ∧
        (![Lp, L0, Li] k).1 = bandSystemSet c' a' ∧
        (k = 0 → (IsCrossStrip c' φ overStrip ∨ IsArcCrossStrip a' φ overStrip) ∧
          (IsCrossStrip c' φ underStrip ∨ IsArcCrossStrip a' φ underStrip)) := by
    intro k
    match k with
    | 0 => exact ⟨n, m, c, a, hP, hLp, fun _ => ⟨hover, hunder⟩⟩
    | 1 =>
      obtain ⟨n', m', c', a', hP', hL⟩ := L0.2
      exact ⟨n', m', c', a', hP', hL, fun e => absurd e (by decide)⟩
    | 2 =>
      obtain ⟨n', m', c', a', hP', hL⟩ := Li.2
      exact ⟨n', m', c', a', hP', hL, fun e => absurd e (by decide)⟩
  choose N M cs as hPs hset hstrips using hpar
  have heq : ∀ k k', bandSystemSet (cs k) (as k) \ K = bandSystemSet (cs k') (as k') \ K := by
    have : ∀ k : Fin 3, (![Lp, L0, Li] k).1 \ K = Lp.1 \ K := fun k => by
      match k with
      | 0 => rfl
      | 1 => exact hd0.symm
      | 2 => exact hdi.symm
    intro k k'
    rw [← hset, ← hset, this, this]
  obtain ⟨as', hgood, hmid, hclass, heq', hin, hfix⟩ :=
    exists_goodCentred o.toOther hB hPs hK hKi heq
  set L' : Fin 3 → MarkedLink (𝓡∂ 2) B := fun k =>
    ⟨bandSystemSet (cs k) (as' k), _, _, cs k, as' k, (hgood k).1, rfl⟩
  have hcl : ∀ k, MarkedLinkClass.mk (![Lp, L0, Li] k) = MarkedLinkClass.mk (L' k) := fun k =>
    hclass k _ (L' k) (hset k) rfl
  have hin' : ∀ k, (L' k).1 ∩ K = (![Lp, L0, Li] k).1 ∩ K := fun k =>
    (hin k).trans (by rw [hset k])
  have hstrip : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, σ (t, s) ∈ standardBall) →
        IsCrossStrip (cs 0) φ σ ∨ IsArcCrossStrip (as 0) φ σ →
          IsCrossStrip (cs 0) φ σ ∨ IsArcCrossStrip (as' 0) φ σ := fun σ hσ hs =>
    hs.imp id (isArcCrossStrip_of_eqOn_image (fun j p hp hpK => hfix 0 j p hp hpK)
      fun t ht s hs' => mem_image_of_mem φ (hσ t ht s hs'))
  refine ⟨φ, L' 0, L' 1, L' 2, hφ, hcl 0, hcl 1, hcl 2,
    ⟨_, _, cs 0, as' 0, hgood 0, hmid 0, rfl,
      hstrip _ (fun t ht s hs => overStrip_mem_standardBall (abs_le.2 ht) hs) (hstrips 0 rfl).1,
      hstrip _ (fun t ht s hs => underStrip_mem_standardBall (abs_le.2 ht) hs) (hstrips 0 rfl).2⟩,
    ?_, (hin' 0).trans hp, (hin' 1).trans h0, (hin' 2).trans hi, heq' 0 1, heq' 0 2⟩
  intro L hL
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl <;> exact ⟨_, _, cs _, as' _, hgood _, hmid _, rfl⟩

end Skein.MarkedBridge
