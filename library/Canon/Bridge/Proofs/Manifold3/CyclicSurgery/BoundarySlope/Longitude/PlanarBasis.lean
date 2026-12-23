/-
The circles of the strands are a basis of the group of the piece of a planar split.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Extension.TubesRange
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.GenusZero
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.PlanarHalves
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.Chain

/-!
# A basis by the circles of the strands

Let the group of a manifold be an HNN extension of the first piece of a split whose surface has
trivial capped group, and let the letters of the pairs of circles go injectively to the piece,
onto the image of the surface.  If the circle of each strand keeps infinite order when the others
are filled, then distinct strands have distinct letters, and the circles of the strands are, up
to conjugation, a basis of the group of the piece.

## Main results

* `CyclicSurgery.Split.exists_circleBasis_of_planar`
-/

open Set Function Canon FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (S : Split M)
  [PathConnectedSpace S.surface] (x₀ : S.surface)
  {A A' : Subgroup (FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀))}
  {φ : A ≃* A'} {t : FundamentalGroup M (x₀ : M)}
  {hconj : ∀ a : A, t * S.pieceHomOne x₀ a = S.pieceHomOne x₀ (φ a : _) * t}

/-- **The circles of the strands are a basis**, up to conjugation. -/
theorem exists_circleBasis_of_planar (o : ManifoldOrientation (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hbd : range S.torus ⊆ manifoldBoundary 3 M)
    (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    (hlift : Bijective (HNNExtension.lift (S.pieceHomOne x₀) t hconj))
    (hA : A ≤ (S.surfaceHomOne x₀).range) (hA' : A' ≤ (S.surfaceHomOne x₀).range)
    (hP : (S.pieceHomTwo x₀).range ≤
      ((S.pieceHomOne x₀).comp (S.surfaceHomOne x₀)).range ⊔ Subgroup.zpowers t)
    (htop : S.circleKernel x₀ univ = ⊤) {U : Type} {idx : ↥(univ : Set ℕ) → U}
    (hidx : Surjective idx)
    (hmod : ∀ k k' : (univ : Set ℕ), (k : ℕ) ≡ k' [MOD 2 * S.num] → idx k = idx k')
    (hadj : ∀ k k' : (univ : Set ℕ), Odd (k : ℕ) → (k' : ℕ) ≡ k + 1 [MOD 2 * S.num] →
      idx k' = idx k)
    (h : Monoid.Coprod (FundamentalGroup S.surface x₀ ⧸ S.circleKernel x₀ univ) (FreeGroup U) →*
      FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀))
    (hh : Injective h) (hrange : h.range = (S.surfaceHomOne x₀).range)
    (hstrand : ∀ j, S.strandOne x₀ j ∈ h.range)
    (hcirc : ∀ (k : (univ : Set ℕ)) (f : C(Circle, S.surface)),
      (∀ u, (f u : M) = S.circle k u) → ∀ y, RepresentsLoop y f →
        ∃ c ∈ (S.surfaceHomOne x₀).range,
          S.surfaceHomOne x₀ y = c * h (.inr (.of (idx k))) * c⁻¹ ∨
            S.surfaceHomOne x₀ y = c * (h (.inr (.of (idx k))))⁻¹ * c⁻¹)
    (hord : ∀ j < S.num, ¬ IsOfFinOrder (QuotientGroup.mk' (S.circleKernel
      (Set.inclusion (inter_subset_left : S.surface ⊆ S.pieceOne) x₀)
        (filledCircles ((Finset.range S.num).erase j))) (S.pieceLoop x₀ j))) :
    ∃ e : FreeGroup (Fin S.num) ≃* FundamentalGroup S.pieceOne
        (Set.inclusion inter_subset_left x₀),
      ∀ j : Fin S.num, RepresentsLoop (e (.of j)) (S.pieceCircle (2 * (j : ℕ) + 1)) := by
  classical
  let low : ℕ → (univ : Set ℕ) := fun j => ⟨2 * j + 1, mem_univ _⟩
  let gen : U → FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀) := fun u =>
    h (.inr (.of u))
  have hlow : ∀ j, IsConj (gen (idx (low j))) (S.pieceLoop x₀ j) ∨
      IsConj (gen (idx (low j)))⁻¹ (S.pieceLoop x₀ j) := fun j => by
    obtain ⟨c, -, hc⟩ := hcirc (low j) (S.circleMap (2 * j)) (fun _ => rfl) _
      (S.representsLoop_loop x₀ (2 * j))
    exact hc.imp (fun e => isConj_iff.2 ⟨c, e.symm⟩) fun e => isConj_iff.2 ⟨c, e.symm⟩
  -- each pair has one odd strand
  have hsurj : Surjective fun j : Fin S.num => idx (low j) := fun u => by
    obtain ⟨k, rfl⟩ := hidx u
    obtain ⟨k', ⟨j, hj, hk'⟩, hkk⟩ := exists_filledCircles_modEq S.num_pos (k : ℕ)
    refine ⟨⟨j, Finset.mem_range.1 hj⟩, ?_⟩
    rcases hk' with rfl | rfl
    · exact (hmod k (low j) hkk).symm
    · exact ((hmod k ⟨2 * j + 2, mem_univ _⟩ hkk).trans
        (hadj (low j) ⟨2 * j + 2, mem_univ _⟩ (odd_two_mul_add_one j) (Nat.ModEq.refl _))).symm
  have hinj : Injective fun j : Fin S.num => idx (low j) := fun a b hab => by
    by_contra hne
    refine hord a a.2 ?_
    set N := S.circleKernel (Set.inclusion (inter_subset_left : S.surface ⊆ S.pieceOne) x₀)
      (filledCircles ((Finset.range S.num).erase (a : ℕ)))
    have hb : S.pieceLoop x₀ b ∈ N := by
      simp only [N, S.circleKernel_filledCircles]
      exact Subgroup.subset_normalClosure ⟨b, Finset.mem_erase.2
        ⟨fun e => hne (Fin.ext e.symm), Finset.mem_range.2 b.2⟩, rfl⟩
    have key : ∀ {g g' : FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀)},
        IsConj g g' → (g ∈ N ↔ g' ∈ N) := fun {g g'} hgg => by
      obtain ⟨c, rfl⟩ := isConj_iff.1 hgg
      refine ⟨fun hg => (inferInstance : N.Normal).conj_mem _ hg c, fun hg => ?_⟩
      have hg' := (inferInstance : N.Normal).conj_mem _ hg c⁻¹
      rwa [show c⁻¹ * (c * g * c⁻¹) * c⁻¹⁻¹ = g by group] at hg'
    suffices hmem : S.pieceLoop x₀ a ∈ N by
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).2 hmem]
      exact IsOfFinOrder.one
    have hgen : gen (idx (low a)) ∈ N := by
      rw [show idx (low (a : ℕ)) = idx (low (b : ℕ)) from hab]
      rcases hlow b with e | e
      exacts [(key e).2 hb, inv_mem_iff.1 ((key e).2 hb)]
    rcases hlow a with e | e
    exacts [(key e).1 hgen, (key e).1 (inv_mem hgen)]
  let θ : Fin S.num ≃ U := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have : Subsingleton (FundamentalGroup S.surface x₀ ⧸ S.circleKernel x₀ univ) := by
    rw [htop]
    exact QuotientGroup.subsingleton_quotient_top
  have hspine := S.loopsIn_tubesOne_le x₀ h.range (fun d => hrange.symm ▸ ⟨d, rfl⟩) hstrand
  rw [← MonoidHom.range_comp] at hspine
  obtain ⟨e, he⟩ := S.exists_basis_of_planar x₀ o hirr hbd h₁ h₂ hflat hlift h hh
    (hrange ▸ hA) (hrange ▸ hA') hspine
    (by rw [MonoidHom.range_comp, hrange, ← MonoidHom.range_comp]; exact hP)
    θ (fun j => S.pieceLoop x₀ j) (fun j => hlow j)
  refine ⟨e, fun j => ?_⟩
  have hr := (S.representsLoop_loop x₀ (2 * (j : ℕ))).map
    ⟨Set.inclusion (inter_subset_left : S.surface ⊆ S.pieceOne), continuous_inclusion _⟩
  rw [show (⟨Set.inclusion (inter_subset_left : S.surface ⊆ S.pieceOne),
    continuous_inclusion _⟩ : C(S.surface, S.pieceOne)).comp (S.circleMap (2 * (j : ℕ))) =
      S.pieceCircle (2 * (j : ℕ) + 1) from rfl] at hr
  exact hr.iff_isConj.2 (he j).symm

end CyclicSurgery.Split

end
