/-
Inverses of injective piecewise-affine maps on compact sets.
-/
import Canon.Lemmas.PiecewiseLinear.Cells
import Canon.Other.Proofs.Lemmas.Manifold.PL
import Canon.Other.Proofs.Lemmas.Manifold.PL.Cells
import Canon.Other.Proofs.Lemmas.Manifold.PL.Piece

/-!
# Inverses of piecewise-affine bijections

An injective piecewise-affine map on a compact union of finitely many compact convex sets has a
piecewise-affine inverse.  So a piecewise-affine bijection from such a set can be turned round.

## Main results

* `Canon.Ends.isPiecewiseAffineOn_of_leftInvOn`: the inverse is piecewise affine.
* `Canon.Ends.exists_symm`: a piecewise-affine bijection turned round.
-/

open Set Topology

namespace Canon.Ends

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Affine functions and constants are piecewise affine. -/
theorem isPiecewiseAffineOn_const (c : F) (s : Set E) :
    IsPiecewiseAffineOn (fun _ : E ↦ c) s :=
  (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ E c) s).congr
    fun _ _ ↦ rfl

/-- A left inverse, on the image of a compact set, of a map which is continuous there is
continuous. -/
theorem continuousOn_of_leftInvOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {S : Set X} {f : X → Y} {g : Y → X} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hg : LeftInvOn g f S) : ContinuousOn g (f '' S) := by
  refine continuousOn_iff_isClosed.2 fun C hC ↦ ⟨f '' (S ∩ C),
    ((hS.inter_right hC).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨⟨x, ⟨hx, by rwa [mem_preimage, hg hx] at hy⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, hxC⟩, rfl⟩, -⟩
    exact ⟨by rwa [mem_preimage, hg hx], x, hx, rfl⟩

variable [FiniteDimensional ℝ F]

/-- The left inverse of a piecewise-affine map on a compact set covered by finitely many compact
convex subsets of its domain is piecewise affine. -/
theorem isPiecewiseAffineOn_of_leftInvOn {ι : Type*} [Finite ι] {C : ι → Set E} {S D : Set E}
    {f : E → F} {g : F → E} (hC : ∀ i, Convex ℝ (C i)) (hCc : ∀ i, IsCompact (C i))
    (hCD : ∀ i, C i ⊆ D) (hSC : S ⊆ ⋃ i, C i) (hS : IsCompact S) (hSD : S ⊆ D)
    (hf : IsPiecewiseAffineOn f D) (hinj : InjOn f D) (hg : LeftInvOn g f S) :
    IsPiecewiseAffineOn g (f '' S) := by
  have hcover := fun i ↦ (hf.mono (hCD i)).exists_polyhedral_cover (hC i) (hCc i)
  choose P hP hcov hPg using hcover
  have hinv : ∀ p : Σ i, P i, ∃ b : F →ᴬ[ℝ] E,
      ∀ x ∈ C p.1 ∩ halfSpaceInter p.2.1, b (f x) = x := by
    rintro ⟨i, L, hL⟩
    obtain ⟨a, ha⟩ := hPg i L hL
    have hinj' : InjOn a (C i ∩ halfSpaceInter L) := fun x hx y hy h ↦
      hinj (hCD i hx.1) (hCD i hy.1) ((ha hx).trans (h.trans (ha hy).symm))
    obtain ⟨b, hb⟩ := PiecewiseLinear.exists_affine_leftInverse
      ((hC i).inter (convex_halfSpaceInter L)) (a : E →ᵃ[ℝ] F) hinj'
    exact ⟨⟨b, b.continuous_of_finiteDimensional⟩,
      fun x hx ↦ by rw [ha hx]; exact hb x hx⟩
  choose b hb using hinv
  have : ∀ i, Finite (P i) := fun i ↦ (hP i).to_subtype
  refine isPiecewiseAffineOn_of_selection (continuousOn_of_leftInvOn hS (hf.1.mono hSD) hg)
    (range b) (finite_range b) ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, hxi⟩ := mem_iUnion.1 (hSC hx)
  obtain ⟨L, hL, hxL⟩ := hcov i x hxi
  exact ⟨b ⟨i, L, hL⟩, mem_range_self _, (hg hx).trans (hb ⟨i, L, hL⟩ x ⟨hxi, hxL⟩).symm⟩

/-- A piecewise-affine bijection from a compact union of finitely many compact convex sets has a
piecewise-affine inverse. -/
theorem exists_symm {ι : Type*} [Finite ι] {C : ι → Set E} {s : Set E} {t : Set F} {f : E → F}
    (hC : ∀ i, Convex ℝ (C i)) (hCc : ∀ i, IsCompact (C i)) (hs : s = ⋃ i, C i)
    (hf : IsPiecewiseAffineBijOn f s t) :
    ∃ g, IsPiecewiseAffineBijOn g t s ∧ InvOn g f s t := by
  have hinv := hf.bijOn.invOn_invFunOn
  refine ⟨Function.invFunOn f s, ⟨?_, hf.bijOn.symm hinv.symm⟩, hinv⟩
  rw [← hf.bijOn.image_eq]
  exact isPiecewiseAffineOn_of_leftInvOn hC hCc (fun i ↦ hs ▸ subset_iUnion C i) hs.le
    (hs ▸ isCompact_iUnion hCc) subset_rfl hf.isPiecewiseAffineOn hf.bijOn.injOn hinv.1

end Canon.Ends
