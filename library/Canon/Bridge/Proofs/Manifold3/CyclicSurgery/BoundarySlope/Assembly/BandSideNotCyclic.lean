/-
A band side makes the group of a distant filling non-cyclic.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.Swap
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Extension.FillingNotCyclic
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Extension.SurfaceInBand
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Extension.TubesRange
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.TowerFrame.FromSplit
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Sides

/-!
# A band side and a filling at distance two

The towers over the data of a band side and a second side give homomorphisms of the two sides over
the relation of a slope at distance at least two, injective on the closed tubed surface.  Surface
groups of the band are conjugate into that of the tubed surface, and the band holds the loops of
the spine, so the extension over the pushed surface refutes a cyclic filling.  Two band sides do
so in the same way over both pushed surfaces.

## Main results

* `CyclicSurgery.Split.not_isCyclic_filling_of_bandSide`: a band side and a second side.
* `CyclicSurgery.Split.not_isCyclic_filling_of_bandSides`: two band sides.
-/

open Set Function Topology Canon
open scoped Manifold ContDiff
open Manifold3.CyclicSurgery (Tower.strandWord Tower.BandData Tower.SideData)
open CyclicSurgery.Compress (loopsIn)

noncomputable section

namespace CyclicSurgery.Split

section

variable {M : Type} [TopologicalSpace M] (S : Split M) [PathConnectedSpace S.surface]
  (x₀ : S.surface)

/-- The strands of the first piece repeat after `num` of them. -/
theorem strandOne_add_num (j : ℕ) : S.strandOne x₀ (j + S.num) = S.strandOne x₀ j := by
  have e : ∀ l : ℕ, (((0 : ℤ), ((l + 2 * S.num : ℕ) : ℤ)) : ℤ × ℤ) =
      ((0 : ℤ), (l : ℤ)) + ((0 : ℤ), 2 * (S.num : ℤ) * 1) :=
    fun l => by ext <;> simp
  refine Eq.trans ?_ (S.planeClass_add x₀ inter_subset_left (P := (0, ((2 * j + 1 : ℕ) : ℤ)))
    (Q := (0, ((2 * j + 1 + 1 : ℕ) : ℤ))) 0 1
    (fun _ hz => S.annulus_subset_pieceOne (odd_two_mul_add_one j) (S.mapsTo_segment_strand _ hz))
    ?_)
  · unfold strandOne strand
    congr 1 <;> rw [← e] <;> congr 2 <;> omega
  · intro z hz
    rw [← e, ← e] at hz
    refine S.annulus_subset_pieceOne (l := 2 * (j + S.num) + 1) (odd_two_mul_add_one _) ?_
    refine S.mapsTo_segment_strand _ ?_
    rwa [show 2 * (j + S.num) + 1 = 2 * j + 1 + 2 * S.num by ring,
      show 2 * j + 1 + 2 * S.num + 1 = 2 * j + 1 + 1 + 2 * S.num by ring]

/-- A subgroup with the strands up to `num` has all of them. -/
theorem strandOne_mem {H : Subgroup (FundamentalGroup S.pieceOne
      (Set.inclusion inter_subset_left x₀))}
    (h : ∀ j < S.num, S.strandOne x₀ j ∈ H) (j : ℕ) : S.strandOne x₀ j ∈ H := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases lt_or_ge j S.num with hj | hj
    · exact h j hj
    · rw [← Nat.sub_add_cancel hj, strandOne_add_num]
      exact ih _ (Nat.sub_lt (S.num_pos.trans_le hj) S.num_pos)

/-- The exponents of a slope give coprime exponents of the circle and of the strands. -/
theorem isCoprime_sign_mul {a b : ℤ} (hab : IsCoprime a b) (hb : b ≠ 0) :
    IsCoprime (b.sign * a) (b.natAbs : ℤ) := by
  rcases hb.lt_or_gt with h | h
  · rw [Int.sign_eq_neg_one_of_neg h, neg_one_mul, Int.ofNat_natAbs_of_nonpos h.le]
    exact hab.neg_neg
  · rw [Int.sign_eq_one_of_pos h, one_mul, Int.natAbs_of_nonneg h.le]
    exact hab

end

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (S : Split M)
  [PathConnectedSpace S.surface] (x₀ : S.surface) {W : Type} [TopologicalSpace W] {a b : ℤ}
  {j : M → W} {g : Unit → Metric.closedBall (0 : ℂ) 1 × Circle → W} {K : Type} [Group K]

omit [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- A band side holds the loops of the spine. -/
theorem loopsIn_tubesOne_le_band {cap : FundamentalGroup S.surface x₀ →* K}
    {ep : Fin S.num → FundamentalGroup S.surface x₀}
    (P : Tower.BandData (S.surfaceHomOne x₀) (S.strandOne x₀) ep cap) :
    loopsIn (A := S.tubesOne) (x₀ := (x₀ : M)) (Or.inl x₀.2) ≤
      ((S.pieceHomOne x₀).comp P.h).range := by
  rw [MonoidHom.range_comp]
  exact S.loopsIn_tubesOne_le x₀ P.h.range (fun d => ⟨P.ip d, P.h_ip d⟩)
    (S.strandOne_mem x₀ fun i hi => ⟨P.str i, P.h_str i hi⟩)

omit [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- A band side of the second piece holds the loops of its spine. -/
theorem loopsIn_swap_tubesOne_le_band {cap : FundamentalGroup S.surface x₀ →* K}
    {em : Fin S.num → FundamentalGroup S.surface x₀}
    (Q : Tower.BandData (S.surfaceHomTwo x₀) (S.strandTwo x₀) em cap) :
    loopsIn (A := S.swap.tubesOne) (x₀ := (x₀ : M)) (Or.inl (S.swap_surface.ge x₀.2)) ≤
      ((S.pieceHomTwo x₀).comp Q.h).range := by
  rw [MonoidHom.range_comp]
  refine S.swap.loopsIn_tubesOne_le (S.swapIncl x₀) Q.h.range (fun d => ?_)
    (S.swap.strandOne_mem (S.swapIncl x₀) fun i hi => ⟨Q.str i, (Q.h_str i hi).trans
      (S.swap_strandOne x₀ i).symm⟩)
  let back : C(S.swap.surface, S.surface) :=
    ⟨fun y => ⟨y, y.2.2, y.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨d₀, rfl⟩ : ∃ d₀, FundamentalGroup.map S.swapIncl x₀ d₀ = d := by
    refine ⟨FundamentalGroup.map back (S.swapIncl x₀) d, ?_⟩
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective d
    exact congrArg FundamentalGroup.fromPath
      (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ => rfl)))
  exact ⟨Q.ip d₀, (Q.h_ip d₀).trans (S.surfaceHomOne_swap x₀ d₀).symm⟩

/-- **A band side refutes a cyclic filling at distance two.**  With the data of a band side and of
a second side over the capping of the surface, the filling along a slope that meets the first
circle at least twice has no cyclic group. -/
theorem not_isCyclic_filling_of_bandSide (o : ManifoldOrientation (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hbd : range S.torus ⊆ manifoldBoundary 3 M)
    (hab : IsCoprime a b) (hb : 2 ≤ b.natAbs)
    (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ a, u ^ b)) W)
    (hg : Manifold3.IsDehnFillingGluing j g (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ a, u ^ b)))
    (hD₁ : Injective (S.surfaceHomOne x₀)) (hD₂ : Injective (S.surfaceHomTwo x₀))
    (hprod : (List.ofFn fun i : Fin S.num =>
      S.loop x₀ (2 * (i : ℕ)) * (S.loop x₀ (2 * (i : ℕ) + 1))⁻¹).prod ∈
        commutator (FundamentalGroup S.surface x₀))
    {cap : FundamentalGroup S.surface x₀ →* K} (hcap : cap.ker = S.circleKernel x₀ univ)
    (P : Tower.BandData (S.surfaceHomOne x₀) (S.strandOne x₀)
      (fun i : Fin S.num => S.loop x₀ (2 * (i : ℕ))) cap)
    (N : Tower.SideData (S.surfaceHomTwo x₀) (S.strandTwo x₀)
      (fun i : Fin S.num => S.loop x₀ (2 * (i : ℕ) + 1)) cap) :
    ¬ IsCyclic (FundamentalGroup W (j x₀)) := by
  have hb0 : b ≠ 0 := by omega
  obtain ⟨G, _, ψp, ψm, hag, hrel, hinj⟩ := Manifold3.CyclicSurgery.Tower.exists_injective_tube
    P N S.num_pos (S.loop x₀) (S.loop_two_mul_num x₀) (fun _ => rfl) (fun _ => rfl)
    (fun i _ => S.conj_strandOne x₀ i) (fun i _ => S.conj_strandTwo x₀ i)
    (fun _ hl => S.cap_loop_eq_one x₀ hcap hl)
    (fun _ hd => S.mem_normalClosure_of_cap_eq_one x₀ hcap hd) hprod hb
    (isCoprime_sign_mul hab hb0)
  obtain ⟨u, v, huv⟩ := P.notComm
  exact S.not_isCyclic_filling x₀ o hirr hbd hab hb0 h₁ h₂ hflat hW hg hD₁ hD₂ P.h P.injective_h
    (S.loopsIn_tubesOne_le_band x₀ P) P.ip P.h_ip P.str P.h_str ψp ψm hag hrel
    (fun _ hn φ hφ => injective_comp_of_injective_inl ψp hinj hn φ hφ)
    (x := Monoid.Coprod.inl u) (y := Monoid.Coprod.inl v) (fun h => huv (hinj (by simpa using h)))

/-- **Two band sides refute a cyclic filling at distance two.**  The same with a band on each
side. -/
theorem not_isCyclic_filling_of_bandSides (o : ManifoldOrientation (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hbd : range S.torus ⊆ manifoldBoundary 3 M)
    (hab : IsCoprime a b) (hb : 2 ≤ b.natAbs)
    (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    (hW : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ a, u ^ b)) W)
    (hg : Manifold3.IsDehnFillingGluing j g (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ a, u ^ b)))
    (hD₁ : Injective (S.surfaceHomOne x₀)) (hD₂ : Injective (S.surfaceHomTwo x₀))
    (hprod : (List.ofFn fun i : Fin S.num =>
      S.loop x₀ (2 * (i : ℕ)) * (S.loop x₀ (2 * (i : ℕ) + 1))⁻¹).prod ∈
        commutator (FundamentalGroup S.surface x₀))
    {cap : FundamentalGroup S.surface x₀ →* K} (hcap : cap.ker = S.circleKernel x₀ univ)
    (hK : TreeSpelling.IsLocallyIndicable K)
    (P : Tower.BandData (S.surfaceHomOne x₀) (S.strandOne x₀)
      (fun i : Fin S.num => S.loop x₀ (2 * (i : ℕ))) cap)
    (Q : Tower.BandData (S.surfaceHomTwo x₀) (S.strandTwo x₀)
      (fun i : Fin S.num => S.loop x₀ (2 * (i : ℕ) + 1)) cap) :
    ¬ IsCyclic (FundamentalGroup W (j x₀)) := by
  have hb0 : b ≠ 0 := by omega
  obtain ⟨G, _, ψp, ψm, hag, hrel, hinjp, hinjm⟩ :=
    Manifold3.CyclicSurgery.Tower.exists_injective_tubes hK
    P Q S.num_pos (S.loop x₀) (S.loop_two_mul_num x₀) (fun _ => rfl) (fun _ => rfl)
    (fun i _ => S.conj_strandOne x₀ i) (fun i _ => S.conj_strandTwo x₀ i)
    (fun _ hl => S.cap_loop_eq_one x₀ hcap hl)
    (fun _ hd => S.mem_normalClosure_of_cap_eq_one x₀ hcap hd) hprod hb
    (isCoprime_sign_mul hab hb0)
  obtain ⟨u, v, huv⟩ := P.notComm
  exact S.not_isCyclic_filling_pair x₀ o hirr hbd hab hb0 h₁ h₂ hflat hW hg hD₁ hD₂ P.h
    P.injective_h (S.loopsIn_tubesOne_le_band x₀ P) P.ip P.h_ip P.str P.h_str Q.h Q.injective_h
    (S.loopsIn_swap_tubesOne_le_band x₀ Q) Q.ip Q.h_ip Q.str Q.h_str ψp ψm hag hrel
    (fun _ hn φ hφ => injective_comp_of_injective_inl ψp hinjp hn φ hφ)
    (fun _ hn φ hφ => injective_comp_of_injective_inl ψm hinjm hn φ hφ)
    (x := Monoid.Coprod.inl u) (y := Monoid.Coprod.inl v) (fun h => huv (hinjp (by simpa using h)))

end CyclicSurgery.Split

end
