/-
Generators of a splitting carried by a homeomorphism.
-/
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.Basics
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingImage

/-!
# Splittings carried by homeomorphisms

A homeomorphism carries generators of a splitting to generators of the image splitting with the
same words, on which a representation has the torsion of its composite with the map of the
fundamental groups.

* `Gauge.SplittingTorsion.SplittingGenerators.image`.
* `Gauge.SplittingTorsion.SplittingGenerators.torsion_image`.
-/

open Set Topology Matrix FundamentalGroup Canon
open scoped Manifold

noncomputable section

namespace Gauge.SplittingTorsion.SplittingGenerators

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {g : ℕ} {U V : Set M} (S : SplittingGenerators g U V) (h : M ≃ₜ N)

/-- The homeomorphism of the surfaces. -/
def surfaceHomeomorph (U V : Set M) : ↥(U ∩ V) ≃ₜ ↥(h '' U ∩ h '' V) :=
  (h.image (U ∩ V)).trans (Homeomorph.setCongr (image_inter h.injective))

/-- The map of fundamental groups of a homeomorphism, as an isomorphism. -/
def mapEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (f x) :=
  MulEquiv.ofBijective _ (fundamentalGroup_map_bijective_of_homeomorph f x)

/-- The generators of the image splitting. -/
def image : SplittingGenerators g (h '' U) (h '' V) where
  splitting := S.splitting.image h
  base := surfaceHomeomorph h U V S.base
  a i := mapEquiv (surfaceHomeomorph h U V) S.base (S.a i)
  b i := mapEquiv (surfaceHomeomorph h U V) S.base (S.b i)
  generators := S.generators.map (f := (mapEquiv (surfaceHomeomorph h U V) S.base).toMonoidHom)
    (MulEquiv.bijective _)
  freeLeft := S.freeLeft.trans (mapEquiv (h.image U) (Set.inclusion inter_subset_left S.base))
  freeRight := S.freeRight.trans (mapEquiv (h.image V) (Set.inclusion inter_subset_right S.base))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem generator_image (j : Fin g × Fin 2) :
    (S.image h).generator j = mapEquiv (surfaceHomeomorph h U V) S.base (S.generator j) := by
  obtain ⟨i, k⟩ := j
  fin_cases k <;> rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem leftWord_image : (S.image h).leftWord = S.leftWord := by
  funext j
  refine (MulEquiv.symm_apply_eq _).2 ?_
  rw [generator_image]
  show _ = mapEquiv (h.image U) _ (S.freeLeft (S.leftWord j))
  rw [leftWord, MulEquiv.apply_symm_apply]
  induction S.generator j using Path.Homotopic.Quotient.ind with | mk γ => rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem rightWord_image : (S.image h).rightWord = S.rightWord := by
  funext j
  refine (MulEquiv.symm_apply_eq _).2 ?_
  rw [generator_image]
  show _ = mapEquiv (h.image V) _ (S.freeRight (S.rightWord j))
  rw [rightWord, MulEquiv.apply_symm_apply]
  induction S.generator j using Path.Homotopic.Quotient.ind with | mk γ => rfl

variable {n : Type} [Fintype n] [DecidableEq n] {x₀ : M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- **The torsion of the image.** -/
theorem torsion_image (ρ : FundamentalGroup N (h x₀) →* specialOrthogonalGroup n ℝ)
    (q : Path x₀ (S.base : M)) :
    (S.image h).torsion ρ (q.map h.continuous) =
      S.torsion (ρ.comp (FundamentalGroup.map (h : C(M, N)) x₀)) q := by
  have key : ∀ z, (fundamentalGroupMulEquivOfPath (q.map h.continuous)).symm
      (FundamentalGroup.map (h : C(M, N)) S.base z) =
      FundamentalGroup.map (h : C(M, N)) x₀ ((fundamentalGroupMulEquivOfPath q).symm z) := by
    intro z
    rw [MulEquiv.symm_apply_eq]
    conv_lhs => rw [← (fundamentalGroupMulEquivOfPath q).apply_symm_apply z]
    exact map_equivOfPath (h : C(M, N)) q _
  have hrep : ∀ z, (S.image h).matrixRep ρ (q.map h.continuous)
      (FundamentalGroup.map (h : C(M, N)) S.base z) =
      S.matrixRep (ρ.comp (FundamentalGroup.map (h : C(M, N)) x₀)) q z := fun z =>
    congrArg (fun y => (ρ y : Matrix n n ℝ)) (key z)
  have hl : ((S.image h).matrixRep ρ (q.map h.continuous)).comp (S.image h).leftLoops =
      (S.matrixRep (ρ.comp (FundamentalGroup.map (h : C(M, N)) x₀)) q).comp S.leftLoops := by
    refine MonoidHom.ext fun w => ?_
    simp only [MonoidHom.comp_apply]
    rw [← hrep]
    congr 1
    show FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(h '' U), N)) _
        (mapEquiv (h.image U) (Set.inclusion inter_subset_left S.base) (S.freeLeft w)) =
      FundamentalGroup.map (h : C(M, N)) (S.base : M)
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, M))
          (Set.inclusion inter_subset_left S.base) (S.freeLeft w))
    induction S.freeLeft w using Path.Homotopic.Quotient.ind with | mk γ => rfl
  have hr : ((S.image h).matrixRep ρ (q.map h.continuous)).comp (S.image h).rightLoops =
      (S.matrixRep (ρ.comp (FundamentalGroup.map (h : C(M, N)) x₀)) q).comp S.rightLoops := by
    refine MonoidHom.ext fun w => ?_
    simp only [MonoidHom.comp_apply]
    rw [← hrep]
    congr 1
    show FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(h '' V), N)) _
        (mapEquiv (h.image V) (Set.inclusion inter_subset_right S.base) (S.freeRight w)) =
      FundamentalGroup.map (h : C(M, N)) (S.base : M)
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, M))
          (Set.inclusion inter_subset_right S.base) (S.freeRight w))
    induction S.freeRight w using Path.Homotopic.Quotient.ind with | mk γ => rfl
  show pairTorsion (SurfaceWord.orientableWord g) (S.image h).leftWord (S.image h).rightWord
      (((S.image h).matrixRep ρ (q.map h.continuous)).comp (S.image h).leftLoops)
      (((S.image h).matrixRep ρ (q.map h.continuous)).comp (S.image h).rightLoops) = _
  rw [leftWord_image, rightWord_image, hl, hr]
  rfl

end Gauge.SplittingTorsion.SplittingGenerators
