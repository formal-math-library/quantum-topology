/-
Capping of a compact oriented surface inside the closed model surface of its genus.
-/
import Canon.Bridge.Proofs.Surface.ClosedModelOrientation
import Canon.Bridge.Proofs.Surface.SmallDiscs
import Canon.Bridge.Proofs.Surface.StandardModel
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Surface.BorderedClassification

/-!
# Capping a compact surface in the closed model

A compact oriented surface of type `(g, n, 0)` is diffeomorphic, preserving orientation, to the
closed model surface of genus `g` less `n` open discs, whose centres and supports can be chosen.
The model with the discs removed is a manifold with boundary: round a point of a rim, the squared
norm in the coordinate of the disc is the first coordinate of a chart.

## Main results

* `QuantumRep.exists_capping_closedModel`: the capping.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

open Canon.HandlebodyProfile Canon.StandardSurface

variable {g : ℕ}

/-- A compact oriented surface of genus `g` with `n` boundary circles is embedded in the closed
model surface, preserving orientation, as the complement of `n` open discs about given points
inside given neighbourhoods of them. -/
theorem exists_capping_closedModel {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {n : ℕ} (hS : _root_.Surface.IsOfType S g n 0)
    (p : Fin n → Surface g) (hp : Injective p) (U : Fin n → Set (Surface g))
    (hU : ∀ i, IsOpen (U i) ∧ p i ∈ U i) :
    ∃ (ι : S → Surface g) (e : Fin n → EuclideanSpace ℝ (Fin 2) → Surface g),
      ContMDiff (𝓡∂ 2) (𝓡 2) ∞ ι ∧ Injective ι ∧
        (∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) ι x)) ∧
        o.Preserves (closedModelOrientation g) ι ∧
        (∀ i, ContMDiff (𝓡 2) (𝓡 2) ∞ (e i) ∧ Injective (e i) ∧
          (∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) (e i) z)) ∧ e i 0 = p i ∧ range (e i) ⊆ U i) ∧
        Pairwise (fun i j => Disjoint (range (e i)) (range (e j))) ∧
        range ι = (⋃ i, e i '' ball 0 1)ᶜ ∧
        ι '' (𝓡∂ 2).boundary S = ⋃ i, e i '' sphere 0 1 := by
  obtain ⟨Φ, hΦ, hd⟩ := Manifold.exists_smallDiscs hp hU
  have hsrc := fun i => (hΦ i).1
  have hemb := fun i => Manifold.isOpenEmbedding_of_source_eq_univ (hsrc i)
  -- the model with the discs removed has the type of `S`
  obtain ⟨h⟩ := _root_.Surface.nonempty_homeomorph_closedModel_standard g
  have hL : _root_.Surface.IsOfType ↥(⋃ i, Φ i '' ball 0 1)ᶜ g n 0 := by
    refine ⟨fun i => h ∘ Φ i, ∅, fun i => h.isOpenEmbedding.comp (hemb i),
      fun i j hij => ?_, fun i => by simp, rfl, ⟨h.subtype fun x => ?_⟩⟩
    · simp only [image_comp]
      exact (disjoint_image_iff h.injective).2
        ((hd hij).mono (image_subset_range _ _) (image_subset_range _ _))
    · simp [h.injective.eq_iff]
  have hne : ((⋃ i, Φ i '' ball 0 1)ᶜ).Nonempty :=
    nonempty_coe_sort.1 hL.connectedSpace.toNonempty
  obtain ⟨_, _, hval, hder, hbd⟩ := Manifold.exists_isManifold_compl_discs hsrc hd hne
  let oL := (closedModelOrientation g).comap
    (Subtype.val : ↥(⋃ i, Φ i '' ball 0 1)ᶜ → Surface g) (hval.of_le (by simp)) hder
  obtain ⟨Ψ, hΨ⟩ := _root_.Surface.exists_diffeomorph_of_isOfType_bordered o oL hS hL
  refine ⟨Subtype.val ∘ Ψ, fun i => Φ i, hval.comp Ψ.contMDiff,
    Subtype.val_injective.comp Ψ.injective, fun x => ?_, fun x => ?_,
    fun i => ⟨?_, (hemb i).injective, Manifold.bijective_mfderiv_of_source_eq_univ (hsrc i),
      (hΦ i).2.1, (hΦ i).2.2⟩, hd, ?_, ?_⟩
  · rw [mfderiv_comp x (hval.mdifferentiable (by simp) _) (Ψ.mdifferentiable (by simp) x)]
    exact (hder _).comp ((Ψ.isLocalDiffeomorph x).bijective_mfderiv (by simp))
  · exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preserves_comap (closedModelOrientation g) _ _ hder (Ψ x)) (hΨ x)
      (hval.mdifferentiable (by simp) _) (Ψ.mdifferentiable (by simp) x)
  · exact contMDiffOn_univ.1 (hsrc i ▸ (Φ i).contMDiffOn_toFun)
  · rw [range_comp, (range_eq_univ (f := ⇑Ψ)).2 Ψ.surjective, image_univ, Subtype.range_coe]
  · rw [image_comp, Ψ.image_boundary (by simp)]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hbd x).1 hx
    · intro hy
      refine ⟨⟨y, fun hb => ?_⟩, (hbd _).2 hy, rfl⟩
      obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hb
      obtain ⟨j, q', hq', he⟩ := mem_iUnion.1 hy
      obtain rfl : j = i := by
        by_contra hji
        exact disjoint_left.1 (hd hji) ⟨q', rfl⟩ ⟨q, he.symm⟩
      obtain rfl := (hemb j).injective he
      exact (mem_ball_zero_iff.1 hq).ne (mem_sphere_zero_iff_norm.1 hq')

end QuantumRep
