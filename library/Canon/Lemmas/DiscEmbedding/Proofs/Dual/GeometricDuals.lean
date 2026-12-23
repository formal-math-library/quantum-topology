/-
The geometric Casson lemma: algebraically dual spheres become geometrically dual.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.SheetDuals

/-!
# Geometrically dual spheres

Thickened discs and sphere tubes in a simply connected manifold whose intersection numbers are
those of dual families are moved by regular homotopies until each disc meets its own sphere in
one point and no other sphere.  This is the lemma by sheets for the covering of the manifold by
itself, where the one sheet number is the intersection number.

## Main results

* `DiscEmbedding.exists_geometricDuals`: the dual families.
-/

open Set Function Filter Metric Manifold OpenPartialHomeomorph
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [SimplyConnectedSpace M] {ι : Type*} [Finite ι]

/-- **The geometric Casson lemma.** -/
theorem exists_geometricDuals [DecidableEq ι] (o : Manifold.Orientation (𝓡∂ 4) M)
    {f : ι → Plane → M} {F : ι → Plane × Plane → M} {g : ι → TwoSphere → M}
    {G : ι → TwoSphere × Plane → M} (h : IsTubeFamily f F g G) (hc : HasSimpleCrossings f g)
    (hlam : ∀ a b, intersectionNumber (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o
      (f a ∘ univUnitBall) (g b) = if a = b then 1 else 0) :
    ∃ (f' : ι → Plane → M) (F' : ι → Plane × Plane → M) (g' : ι → TwoSphere → M)
      (G' : ι → TwoSphere × Plane → M),
      IsTubeFamily f' F' g' G' ∧ (∀ a, IsRescaledNearRim (F a) (F' a)) ∧
      (∀ a, IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) (closedBall 0 1) (ball 0 1) (f a) (f' a)) ∧
      (∀ b, IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) univ univ (g b) (g' b)) ∧
      IsGenericFamilyOn (𝓡 2) f' (closedBall 0 1) ∧ IsGenericFamilyOn (𝓡 2) g' univ ∧
      HasSimpleCrossings f' g' ∧ (∀ c ∈ crossings f' g', c.1.1 = c.2.1) ∧
      ∀ a, ∃! c, c ∈ crossings f' g' ∧ c.1.1 = a := by
  classical
  let : MulAction Unit M :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have hp : IsQuotientCoveringMap (id : M → M) Unit :=
    { Homeomorph.refl M |>.isQuotientMap with
      continuous_const_smul := fun _ => continuous_id
      apply_eq_iff_mem_orbit := fun {e₁ e₂} =>
        ⟨fun he => ⟨(), he.symm⟩, fun ⟨_, he⟩ => he.symm⟩
      disjoint := fun _ => ⟨univ, univ_mem, fun _ _ => rfl⟩ }
  have hsheet : ∀ a b (k : Unit), sheetNumber (Manifold.Orientation.euclidean 2)
      (sphereOrientation 2) o (f a ∘ univUnitBall) (g b) (f a ∘ univUnitBall) (g b) k =
        if a = b ∧ k = 1 then 1 else 0 := fun a b k => by
    rw [if_congr (and_iff_left (Subsingleton.elim k 1)) rfl rfl, ← hlam a b]
    refine finsum_congr fun q => ?_
    split_ifs with he
    · with_reducible rfl
    · rw [intersectionSign_of_ne]; exact fun hq => he hq
  obtain ⟨f', F', g', G', -, -, hfam, hr, hf, hg, hgf, hgg, hc', hd, hu, -⟩ :=
    exists_geometricDuals_of_sheets hp (Diffeomorph.refl (𝓡∂ 4) M ∞).isLocalDiffeomorph o h hc
      (fun a => (h.contMDiffOn_disc a).1.continuousOn) (fun _ _ _ => rfl)
      (fun b => (h.contMDiffOn_sphere b).1.continuous) (fun _ _ => rfl) hsheet
  exact ⟨f', F', g', G', hfam, hr, hf, hg, hgf, hgg, hc', hd, hu⟩

end DiscEmbedding
