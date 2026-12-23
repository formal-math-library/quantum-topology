/-
The insertion of pure braids into links and the relations of links by pure braids do not depend
on the orientation of the manifold, up to mirror images of the braids.
-/
import Canon.Clasper.PureBraid
import Canon.Lemmas.Braid.MirrorGeometric
import Canon.Lemmas.Clasper.PreservesOrReverses
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Pure braid relations and the orientation of the manifold

The cylinder in which a pure braid is inserted into a link is embedded in the manifold `M` by an
orientation-preserving map.  For another orientation of `M` the same map preserves or
reverses orientation; in the second case its composite with the reflection of the cylinder in
the plane of the picture preserves it, and the second link is obtained from the first by the
insertion of the mirror image of the braid.  More generally, the same holds for a cylinder
embedded by any map with bijective differential.

## Main results

* `Clasper.Link.preserves_or_preserves_neg_of_preserves`: an orientation-preserving map of `ℝ³`
  into `M` preserves or reverses every other orientation of `M`.
* `Clasper.Link.IsBraidInsertion.of_orientation`, `Clasper.Link.IsRelatedByBraid.of_orientation`:
  the insertion of a pure braid `b` for one orientation is the insertion of `b` or of its mirror
  image for any other, and likewise for links related by `b`.
* `Clasper.Link.isBraidInsertion_or_mirror_of_bijective`: a braid inserted in a cylinder embedded
  with either orientation is the insertion of that braid or of its mirror image.
-/

open scoped Manifold ContDiff

namespace Clasper

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {a c : ℕ} {P : Fin a × Bool → M}

/-- The differential of a map of `ℝ³` into `M` that preserves orientation is bijective. -/
theorem bijective_mfderiv_of_preserves {o : Manifold.Orientation I M}
    {i : EuclideanSpace ℝ (Fin 3) → M} (h : (Manifold.Orientation.euclidean 3).Preserves o i)
    (x : EuclideanSpace ℝ (Fin 3)) : Function.Bijective (mfderiv (𝓡 3) I i x) := by
  obtain ⟨A, hA, -⟩ := h x
  have hfun : (A : TangentSpace (𝓡 3) x → TangentSpace I (i x)) = mfderiv (𝓡 3) I i x :=
    funext hA
  rw [← hfun]
  exact A.bijective

/-- A smooth map of `ℝ³` into `M` that preserves orientation, for the standard orientation of
`ℝ³` and some orientation of `M`, preserves or reverses every orientation of `M`. -/
theorem preserves_or_preserves_neg_of_preserves {o : Manifold.Orientation I M}
    (o' : Manifold.Orientation I M) {i : EuclideanSpace ℝ (Fin 3) → M}
    (hi : ContMDiff (𝓡 3) I ∞ i) (h : (Manifold.Orientation.euclidean 3).Preserves o i) :
    (Manifold.Orientation.euclidean 3).Preserves o' i ∨
      (Manifold.Orientation.euclidean 3).Preserves (-o') i :=
  preserves_or_preserves_neg_of_bijective o' hi (bijective_mfderiv_of_preserves h)

/-- If a smooth map of `ℝ³` into `M` reverses orientation, its composite with the reflection in
the plane of the picture of a braid preserves orientation. -/
theorem preserves_comp_pictureReflection {o' : Manifold.Orientation I M}
    {i : EuclideanSpace ℝ (Fin 3) → M} (hi : ContMDiff (𝓡 3) I ∞ i)
    (h : (Manifold.Orientation.euclidean 3).Preserves (-o') i) :
    (Manifold.Orientation.euclidean 3).Preserves o' (i ∘ Braid.pictureReflection) := by
  have hv : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ≠ 0 := by
    intro h0
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h0
    simp at this
  have hR : (Manifold.Orientation.euclidean 3).Preserves (-Manifold.Orientation.euclidean 3)
      Braid.pictureReflection := Manifold.Orientation.euclidean_reverses_reflection _ hv
  have hi' : (-Manifold.Orientation.euclidean 3).Preserves o' i :=
    Manifold.Orientation.neg_preserves_iff.2 h
  have hRd : ContMDiff (𝓡 3) (𝓡 3) ∞ Braid.pictureReflection :=
    Braid.pictureReflection.contDiff.contMDiff
  intro x
  exact (hi' (Braid.pictureReflection x)).comp (hR x)
    ((hi.mdifferentiable (by simp)) _) ((hRd.mdifferentiable (by simp)) x)

/-- **A braid put in a cylinder of either orientation.**  If `γ'` agrees with `γ` outside a
cylinder embedded by a smooth map with bijective differential, where `γ` meets it in the trivial
braid and `γ'` in a braid of class `b`, then for every orientation `o` of `M` the link `γ'` is
obtained from `γ` by the insertion of `b` or of the mirror image of `b`. -/
theorem isBraidInsertion_or_mirror_of_bijective (o : Manifold.Orientation I M)
    {γ γ' : Link I M P c} {n : ℕ} {b : Braid.PureBraidGroup n}
    {β : Set (EuclideanSpace ℝ (Fin 3))} {i : EuclideanSpace ℝ (Fin 3) → M}
    (hβ : Braid.IsGeometricBraidOf (b : Braid.BraidGroup n) β) (hi : ContMDiff (𝓡 3) I ∞ i)
    (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 3) I i x))
    (hinj : Set.InjOn i (Braid.braidBox n))
    (h1 : γ.carrier ∩ i '' Braid.braidBox n =
      i '' Braid.geometricBraid ([] : List (Fin (n - 1) × Bool)))
    (h2 : γ'.carrier ∩ i '' Braid.braidBox n = i '' β)
    (harc : ∀ j, ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Set.Icc (0 : ℝ) 1,
      φ (0 : unitInterval) = (0 : unitInterval) ∧
      ∀ t, γ.arc j (φ t) ∉ i '' Braid.braidBox n ∨ γ'.arc j t ∉ i '' Braid.braidBox n →
        γ'.arc j t = γ.arc j (φ t))
    (hcirc : ∀ j, ∃ φ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ,
      (∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) ∧
      ∀ s, γ.toFun j (φ s) ∉ i '' Braid.braidBox n ∨ γ'.toFun j s ∉ i '' Braid.braidBox n →
        γ'.toFun j s = γ.toFun j (φ s)) :
    γ.IsBraidInsertion o γ' b ∨
      γ.IsBraidInsertion o γ'
        (⟨Braid.BraidGroup.mirror n b, Braid.BraidGroup.mirror_mem_pureBraidGroup b.2⟩ :
          Braid.PureBraidGroup n) := by
  rcases preserves_or_preserves_neg_of_bijective o hi hbij with h' | h'
  · exact Or.inl ⟨β, i, hβ, hi, h', hinj, h1, h2, harc, hcirc⟩
  · right
    have hbox : (i ∘ Braid.pictureReflection) '' Braid.braidBox n = i '' Braid.braidBox n := by
      rw [Set.image_comp, Braid.image_pictureReflection_braidBox]
    have hRd : ContMDiff (𝓡 3) (𝓡 3) ∞ Braid.pictureReflection :=
      Braid.pictureReflection.contDiff.contMDiff
    refine ⟨Braid.pictureReflection '' β, i ∘ Braid.pictureReflection, hβ.mirror, hi.comp hRd,
      preserves_comp_pictureReflection hi h', ?_, ?_, ?_, ?_, ?_⟩
    · exact hinj.comp Braid.pictureReflection.injective.injOn
        fun p hp => Braid.pictureReflection_mem_braidBox_iff.2 hp
    · rw [hbox, Set.image_comp, Braid.image_pictureReflection_geometricBraid_nil]
      exact h1
    · rw [hbox, Set.image_comp, ← Set.image_comp Braid.pictureReflection Braid.pictureReflection]
      have hid : (Braid.pictureReflection : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) ∘
          Braid.pictureReflection = id := funext Braid.pictureReflection_pictureReflection
      rw [hid, Set.image_id]
      exact h2
    · simpa only [hbox] using harc
    · simpa only [hbox] using hcirc

/-- **The orientation plays no part in the insertion of a pure braid, up to mirror images.**  If
a link is obtained from another one by the insertion of the pure braid `b` in the manifold `M`
with the orientation `o`, then for every orientation `o'` of `M` it is obtained from it by the
insertion of `b` or of the mirror image of `b`. -/
theorem IsBraidInsertion.of_orientation {o : Manifold.Orientation I M}
    (o' : Manifold.Orientation I M) {γ γ' : Link I M P c} {n : ℕ} {b : Braid.PureBraidGroup n}
    (h : γ.IsBraidInsertion o γ' b) :
    γ.IsBraidInsertion o' γ' b ∨
      γ.IsBraidInsertion o' γ'
        (⟨Braid.BraidGroup.mirror n b, Braid.BraidGroup.mirror_mem_pureBraidGroup b.2⟩ :
          Braid.PureBraidGroup n) := by
  obtain ⟨β, i, hβ, hi, hpres, hinj, h1, h2, harc, hcirc⟩ := h
  exact isBraidInsertion_or_mirror_of_bijective o' hβ hi (bijective_mfderiv_of_preserves hpres)
    hinj h1 h2 harc hcirc

/-- **The orientation plays no part in the relation by a pure braid, up to mirror images.**  If
two links are related by the pure braid `b` in the manifold `M` with the orientation `o`, then
for every orientation `o'` of `M` they are related by `b` or by the mirror image of `b`. -/
theorem IsRelatedByBraid.of_orientation {o : Manifold.Orientation I M}
    (o' : Manifold.Orientation I M) {γ γ' : Link I M P c} {n : ℕ} {b : Braid.PureBraidGroup n}
    (h : γ.IsRelatedByBraid o γ' b) :
    γ.IsRelatedByBraid o' γ' b ∨
      γ.IsRelatedByBraid o' γ'
        (⟨Braid.BraidGroup.mirror n b, Braid.BraidGroup.mirror_mem_pureBraidGroup b.2⟩ :
          Braid.PureBraidGroup n) := by
  obtain ⟨γ₀, γ₀', h0, h0', hins⟩ := h
  rcases hins.of_orientation o' with h' | h'
  · exact Or.inl ⟨γ₀, γ₀', h0, h0', h'⟩
  · exact Or.inr ⟨γ₀, γ₀', h0, h0', h'⟩

end Link

end Clasper
