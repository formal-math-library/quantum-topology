/-
The single points of nearby curves, uniformly on compact sets.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.Approximation

/-!
# Single points on compact sets

On a compact set of points of the limit curve that are simple and share their value with no other
point of their fibre, late curves have over the deformed image of every point exactly one point
with a value near that of the point, nearness being that of a neighbourhood of the diagonal.

## Main results

* `BorderedFloer.Strips.exists_nhds_diagonal`: neighbourhoods of the diagonal.
* `BorderedFloer.Strips.IsApproximation.exists_separating`: uniqueness.
* `BorderedFloer.Strips.IsApproximation.eventually_exists_near`: existence.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis DiscBranchedCover StripCover

noncomputable section

namespace BorderedFloer.Strips

/-- A neighbourhood of the diagonal that carries a neighbourhood of a point into a given one. -/
theorem exists_nhds_diagonal {S : Type*} [TopologicalSpace S] [RegularSpace S] {a₀ : S}
    {N : Set S} (hN : N ∈ 𝓝 a₀) :
    ∃ W : Set (S × S), IsOpen W ∧ (∀ a, (a, a) ∈ W) ∧
      ∀ᶠ a in 𝓝 a₀, ∀ b, (a, b) ∈ W → b ∈ N := by
  obtain ⟨C, hC, hCc, hCN⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 hN)
  refine ⟨Cᶜ ×ˢ univ ∪ univ ×ˢ interior N,
    (hCc.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod isOpen_interior), fun a => ?_, ?_⟩
  · by_cases h : a ∈ C
    · exact .inr ⟨mem_univ _, hCN h⟩
    · exact .inl ⟨h, mem_univ _⟩
  · filter_upwards [hC] with a ha b hb
    rcases hb with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd ha h
    · exact interior_subset h

namespace IsApproximation

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {D : DeformationData v ι κ} {b : ℕ → D.Parameter}

/-- **Uniqueness.** -/
theorem exists_separating (hA : IsApproximation H J Jn x y ρs Pm Pp E u v w Pmn Ppn En un vn)
    (hb : Tendsto b atTop (𝓝 0)) {L : Set X} (hL : IsCompact L)
    (hsimple : ∀ r ∈ L, IsSimplePoint (completion v Pm Pp) r)
    (hsep : ∀ r ∈ L, ∀ q, completion v Pm Pp q = completion v Pm Pp r → u q = u r → q = r) :
    ∃ W : Set (H.Surface × H.Surface), IsOpen W ∧ (∀ a, (a, a) ∈ W) ∧
      ∀ᶠ n in atTop, ∀ r ∈ L, ∀ q q',
        completion (vn n) (Pmn n) (Ppn n) q = completion (D.deform (b n)) Pm Pp r →
        (u r, un n q) ∈ W →
        completion (vn n) (Pmn n) (Ppn n) q' = completion (D.deform (b n)) Pm Pp r →
        (u r, un n q') ∈ W → q = q' := by
  refine hL.induction_on (p := fun s => ∃ W : Set (H.Surface × H.Surface), IsOpen W ∧
      (∀ a, (a, a) ∈ W) ∧ ∀ᶠ n in atTop, ∀ r ∈ s, ∀ q q',
        completion (vn n) (Pmn n) (Ppn n) q = completion (D.deform (b n)) Pm Pp r →
        (u r, un n q) ∈ W →
        completion (vn n) (Pmn n) (Ppn n) q' = completion (D.deform (b n)) Pm Pp r →
        (u r, un n q') ∈ W → q = q')
    ⟨univ, isOpen_univ, fun _ => mem_univ _, .of_forall fun n r hr => hr.elim⟩
    (fun s t hst ⟨W, h1, h2, h⟩ => ⟨W, h1, h2, h.mono fun n hn r hr => hn r (hst hr)⟩)
    (fun s t ⟨W, h1, h2, h⟩ ⟨W', h1', h2', h'⟩ => ⟨W ∩ W', h1.inter h1',
      fun a => ⟨h2 a, h2' a⟩, (h.and h').mono fun n hn r hr q q' e hq e' hq' => hr.elim
        (fun hr => hn.1 r hr q q' e hq.1 e' hq'.1) fun hr => hn.2 r hr q q' e hq.2 e' hq'.2⟩)
    fun r₀ hr₀ => ?_
  have := hA.toApproximationOn.borderedRiemannSurface
  have := hA.toApproximationOn.compactSpace
  obtain ⟨N, -, hNo, hrN, hev⟩ := hA.toApproximationOn.exists_nhds_existsUnique D hb
    (mem_closedBall_zero_iff.2 (hA.curve.isStripMap.isDiscMap.norm_le r₀))
      (hsimple r₀ hr₀) (hsep r₀ hr₀)
    (univ_mem (f := 𝓝 (u r₀)))
  obtain ⟨W, hWo, hWd, hWN⟩ := exists_nhds_diagonal (hNo.mem_nhds hrN)
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1
    (hev.and (tendsto_snd.eventually (hA.curve.continuous.1.continuousAt.eventually hWN)))
  exact ⟨{a | pb a}, mem_nhdsWithin_of_mem_nhds hpb, W, hWo, hWd,
    hpa.mono fun n hn r hr q q' e hq e' hq' =>
      (hab hn hr).1.unique ⟨e, (hab hn hr).2 _ hq⟩ ⟨e', (hab hn hr).2 _ hq'⟩⟩

/-- **Existence.** -/
theorem eventually_exists_near (hA : IsApproximation H J Jn x y ρs Pm Pp E u v w Pmn Ppn En un vn)
    (hb : Tendsto b atTop (𝓝 0)) {L : Set X} (hL : IsCompact L)
    (hsimple : ∀ r ∈ L, IsSimplePoint (completion v Pm Pp) r)
    (hsep : ∀ r ∈ L, ∀ q, completion v Pm Pp q = completion v Pm Pp r → u q = u r → q = r)
    {W : Set (H.Surface × H.Surface)} (hW : IsOpen W) (hWd : ∀ a, (a, a) ∈ W) :
    ∀ᶠ n in atTop, ∀ r ∈ L, ∃ q,
      completion (vn n) (Pmn n) (Ppn n) q = completion (D.deform (b n)) Pm Pp r ∧
        (u r, un n q) ∈ W := by
  refine hL.induction_on (p := fun s => ∀ᶠ n in atTop, ∀ r ∈ s, ∃ q,
      completion (vn n) (Pmn n) (Ppn n) q = completion (D.deform (b n)) Pm Pp r ∧
        (u r, un n q) ∈ W)
    (.of_forall fun n r hr => hr.elim) (fun s t hst h => h.mono fun n hn r hr => hn r (hst hr))
    (fun s t h h' => (h.and h').mono fun n hn r hr => hr.elim (hn.1 r) (hn.2 r)) fun r₀ hr₀ => ?_
  obtain ⟨A, B, hA', hB', haA, haB, hAB⟩ := isOpen_prod_iff.1 hW _ _ (hWd (u r₀))
  have := hA.toApproximationOn.borderedRiemannSurface
  have := hA.toApproximationOn.compactSpace
  obtain ⟨N, hNB, -, -, hev⟩ := hA.toApproximationOn.exists_nhds_existsUnique D hb
    (mem_closedBall_zero_iff.2 (hA.curve.isStripMap.isDiscMap.norm_le r₀))
      (hsimple r₀ hr₀) (hsep r₀ hr₀)
    (hB'.mem_nhds haB)
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1
    (hev.and (tendsto_snd.eventually
      (hA.curve.continuous.1.continuousAt.eventually_mem (hA'.mem_nhds haA))))
  refine ⟨{a | pb a}, mem_nhdsWithin_of_mem_nhds hpb, hpa.mono fun n hn r hr => ?_⟩
  obtain ⟨⟨q, ⟨hq, hqN⟩, -⟩, hrA⟩ := hab hn hr
  exact ⟨q, hq, hAB (mk_mem_prod hrA (hNB hqN))⟩

end IsApproximation

end BorderedFloer.Strips
