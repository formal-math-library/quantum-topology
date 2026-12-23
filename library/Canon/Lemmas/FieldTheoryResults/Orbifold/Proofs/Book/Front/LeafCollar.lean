/-
The bicollars of the leaves of the filling of a list inside a gluing.
-/
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Lemmas.Bordism.GluingDomains
import Canon.Lemmas.CGP.GluingExists.Seam
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.Fillings

/-!
# The leaves of a filling and their bicollars

When the filling of a list is glued to a bordism, the filling of every atom of the list is
embedded in the glued bordism, and the bicollar of the seam gives it a bicollar there.  Different
leaves lie apart, together with their bicollars.  A diffeomorphism that preserves the orientation
carries the gluing, and so the leaves, to another closed bordism.

## Main results

* `FieldTheoryResults.Orbifold.preserves_bicollar`: the bicollar of a gluing preserves the orientations.
* `FieldTheoryResults.Orbifold.leaf_embedding`: the leaves inside the gluing.
* `FieldTheoryResults.Orbifold.exists_leafCollars`: their bicollars, with disjoint ranges.
* `FieldTheoryResults.Orbifold.isGluing_of_equiv_closed`: transport to another closed bordism.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB

noncomputable section

universe w

namespace FieldTheoryResults.Orbifold

/-- The bicollar of a gluing preserves the orientations at every point. -/
theorem preserves_bicollar {m : ℕ} {M N P : BordismB.ClosedOrientedManifold m} {W₁ : BordismB M N}
    {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : BordismB.IsGluing W₁ W₂ X j₁ j₂) :
    (Manifold.lineOrientation.prod N.orientation).Preserves X.orientation
      (bicollar W₁ W₂ j₁ j₂) := by
  rintro ⟨s, y⟩
  have hβ := h.isLocalDiffeomorph_bicollar
  have hopen : ∀ o : Manifold.Orientation (𝓡∂ (m + 1)) X.carrier, IsOpen {t : ℝ |
      (Manifold.lineOrientation.prod N.orientation).PreservesAt o (bicollar W₁ W₂ j₁ j₂)
        (t, y)} := fun o => isOpen_iff_mem_nhds.2 fun t ht =>
    (continuous_id.prodMk continuous_const).continuousAt.eventually
      (ht.eventually ((hβ (t, y)).contMDiffAt.of_le (by simp)))
  have hcover : ∀ t : ℝ,
      (Manifold.lineOrientation.prod N.orientation).PreservesAt X.orientation
          (bicollar W₁ W₂ j₁ j₂) (t, y) ∨
        (Manifold.lineOrientation.prod N.orientation).PreservesAt (-X.orientation)
          (bicollar W₁ W₂ j₁ j₂) (t, y) := fun t =>
    Manifold.Orientation.preservesAt_or_neg _ _
      ((hβ (t, y)).mfderivToContinuousLinearEquiv (by simp)).bijective
  by_contra hs
  obtain ⟨t, -, ht, ht'⟩ := isPreconnected_univ _ _ (hopen X.orientation) (hopen (-X.orientation))
    (fun t _ => hcover t) ⟨0, mem_univ _, h.preservesAt_bicollar y⟩
    ⟨s, mem_univ _, (hcover s).resolve_left hs⟩
  exact ht.not_neg ht'

variable {I : Type w} {A : I → BordismB.ExtendedSurface}

namespace ListLeaf

/-- The surfaces of the atoms are open parts of the union of the list. -/
theorem isLocalDiffeomorph_surfaceMap : ∀ (l : FreeMagma (Option I)) (i : ListLeaf l),
    IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (surfaceMap A l i)
  | .of none, i => i.elim
  | .of (some _), _ => (Diffeomorph.refl _ _ _).isLocalDiffeomorph
  | .mul l _, .inl i => fun x =>
    IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorph_surfaceMap l i x)
      (hg := isLocalDiffeomorphAt_inl _)
  | .mul _ l', .inr i => fun x =>
    IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorph_surfaceMap l' i x)
      (hg := isLocalDiffeomorphAt_inr _)

/-- The surfaces of the atoms have their orientations in the union of the list. -/
theorem preserves_surfaceMap : ∀ (l : FreeMagma (Option I)) (i : ListLeaf l),
    (A i.label).surface.orientation.Preserves (listSurface A l).surface.orientation
      (surfaceMap A l i)
  | .of none, i => i.elim
  | .of (some _), _ => Manifold.Orientation.Preserves.id _
  | .mul l _, .inl i => fun x =>
    (Manifold.Orientation.preserves_inl _ _ (surfaceMap A l i x)).comp (preserves_surfaceMap l i x)
      ((isLocalDiffeomorphAt_inl (n := ∞) _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_surfaceMap l i x).mdifferentiableAt (by simp))
  | .mul _ l', .inr i => fun x =>
    (Manifold.Orientation.preserves_inr _ _ (surfaceMap A l' i x)).comp
      (preserves_surfaceMap l' i x)
      ((isLocalDiffeomorphAt_inr (n := ∞) _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_surfaceMap l' i x).mdifferentiableAt (by simp))

/-- Every point of the union of the list lies on the surface of an atom. -/
theorem exists_surfaceMap_eq : ∀ (l : FreeMagma (Option I))
    (z : (listSurface A l).surface.carrier), ∃ i y, surfaceMap A l i y = z
  | .of none, z => isEmptyElim (α := BordismB.ExtendedSurface.empty.surface.carrier) z
  | .of (some _), z => ⟨Unit.unit, z, rfl⟩
  | .mul l _, .inl z => by
    obtain ⟨i, y, rfl⟩ := exists_surfaceMap_eq l z
    exact ⟨.inl i, y, rfl⟩
  | .mul _ l', .inr z => by
    obtain ⟨i, y, rfl⟩ := exists_surfaceMap_eq l' z
    exact ⟨.inr i, y, rfl⟩

/-- The surface of an atom is embedded in the union of the list. -/
theorem injective_surfaceMap : ∀ (l : FreeMagma (Option I)) (i : ListLeaf l),
    Injective (surfaceMap A l i)
  | .of none, i => i.elim
  | .of (some _), _ => injective_id
  | .mul l _, .inl i => Sum.inl_injective.comp (injective_surfaceMap l i)
  | .mul _ l', .inr i => Sum.inr_injective.comp (injective_surfaceMap l' i)

/-- The surfaces of different atoms lie apart in the union of the list. -/
theorem eq_of_surfaceMap_eq : ∀ {l : FreeMagma (Option I)} {i k : ListLeaf l}
    {y : (A i.label).surface.carrier} {z : (A k.label).surface.carrier},
    surfaceMap A l i y = surfaceMap A l k z → i = k
  | .of none, i, _, _, _, _ => i.elim
  | .of (some _), _, _, _, _, _ => rfl
  | .mul _ _, .inl _, .inl _, _, _, he =>
    congrArg Sum.inl (eq_of_surfaceMap_eq (Sum.inl_injective he))
  | .mul _ _, .inr _, .inr _, _, _, he =>
    congrArg Sum.inr (eq_of_surfaceMap_eq (Sum.inr_injective he))
  | .mul _ _, .inl _, .inr _, _, _, he => absurd he Sum.inl_ne_inr
  | .mul _ _, .inr _, .inl _, _, _, he => absurd he Sum.inr_ne_inl

end ListLeaf

variable {N : ∀ a, ExtendedBordismB BordismB.ExtendedSurface.empty (A a)}
  {l : FreeMagma (Option I)} {P : BordismB.ClosedOrientedManifold 2}
  {W : BordismB (listSurface A l).surface P}
  {X : BordismB BordismB.ExtendedSurface.empty.surface P}
  {j₁ : (listFilling N l).toBordismB.carrier → X.carrier} {j₂ : W.carrier → X.carrier}
  (h : BordismB.IsGluing (listFilling N l).toBordismB W X j₁ j₂)

include h in
/-- **A leaf is embedded in the gluing**, as an oriented open part off its boundary. -/
theorem leaf_embedding (i : ListLeaf l) :
    Continuous (j₁ ∘ ListLeaf.map N l i) ∧ Injective (j₁ ∘ ListLeaf.map N l i) ∧
      ∀ w, w ∉ (N i.label).toBordismB.outCollar '' {p | p.1.1 0 = 0} →
        IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (j₁ ∘ ListLeaf.map N l i) w ∧
          (N i.label).toBordismB.orientation.PreservesAt X.orientation
            (j₁ ∘ ListLeaf.map N l i) w := by
  refine ⟨h.continuous_left.comp (ListLeaf.mdifferentiable_map N l i).continuous,
    h.injective_left.comp (ListLeaf.injective_map N l i), fun w hw => ?_⟩
  have hoff : ListLeaf.map N l i w ∉
      (listFilling N l).toBordismB.outCollar '' {p | p.1.1 0 = 0} := by
    rintro ⟨⟨t, z⟩, ht, hz⟩
    obtain ⟨k, y, rfl⟩ := ListLeaf.exists_surfaceMap_eq l z
    rw [← ListLeaf.map_outCollar N l k (t, y)] at hz
    obtain ⟨j, -, hj⟩ := ListLeaf.existsUnique_mem_range N l (ListLeaf.map N l i w)
    obtain rfl : k = i := (hj k ⟨_, hz⟩).trans (hj i ⟨_, rfl⟩).symm
    exact hw ⟨(t, y), ht, ListLeaf.injective_map N l k hz⟩
  exact ⟨IsLocalDiffeomorphAt.comp _ _ (ListLeaf.isLocalDiffeomorph_map N l i w)
      (h.isLocalDiffeomorphAt_left _ hoff),
    (h.preservesAt_left _ hoff).comp (ListLeaf.preserves_map N l i w)
      ((h.isLocalDiffeomorphAt_left _ hoff).mdifferentiableAt (by simp))
      (ListLeaf.mdifferentiable_map N l i w)⟩

include h in
/-- **The leaves have bicollars**: each continues its collar past the seam, outside the leaf, and
the leaves with their bicollars lie apart. -/
theorem exists_leafCollars :
    ∃ β : ∀ i : ListLeaf l, ℝ × (A i.label).surface.carrier → X.carrier,
      (∀ i, Injective (β i) ∧ IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (β i) ∧
        (Manifold.lineOrientation.prod (A i.label).surface.orientation).Preserves
          X.orientation (β i) ∧
        (∀ t y, 0 ≤ t → β i (-t, y) = j₁ (ListLeaf.map N l i
          ((N i.label).toBordismB.outCollar (Manifold.halfLineMk t, y)))) ∧
        ∀ t y, 0 < t → β i (t, y) ∉ range (j₁ ∘ ListLeaf.map N l i)) ∧
      Pairwise fun i k => Disjoint (range (j₁ ∘ ListLeaf.map N l i) ∪ range (β i))
        (range (j₁ ∘ ListLeaf.map N l k) ∪ range (β k)) := by
  let b := bicollar (listFilling N l).toBordismB W j₁ j₂
  have hout : ∀ i t y, 0 ≤ t → b (-t, ListLeaf.surfaceMap A l i y) = j₁ (ListLeaf.map N l i
      ((N i.label).toBordismB.outCollar (Manifold.halfLineMk t, y))) := fun i t y ht => by
    rw [ListLeaf.map_outCollar]
    exact (bicollar_of_nonpos (neg_nonpos.2 ht) _).trans (by rw [neg_neg])
  -- a point of the bicollar in a leaf is on the collar of this leaf
  have hmem : ∀ i k t y w, b (t, ListLeaf.surfaceMap A l k y) = j₁ (ListLeaf.map N l i w) →
      t ≤ 0 ∧ k = i := fun i k t y w he => by
    have ht : t ≤ 0 := (h.bicollar_mem_range_left_iff _).1 ⟨_, he.symm⟩
    refine ⟨ht, ?_⟩
    rw [← neg_neg t, hout k _ y (neg_nonneg.2 ht)] at he
    obtain ⟨j, -, hj⟩ := ListLeaf.existsUnique_mem_range N l (ListLeaf.map N l i w)
    exact (hj k ⟨_, h.injective_left he⟩).trans (hj i ⟨w, rfl⟩).symm
  have hs : ∀ i, MDifferentiable (𝓡 2) (𝓡 2) (ListLeaf.surfaceMap A l i) := fun i =>
    (ListLeaf.isLocalDiffeomorph_surfaceMap l i).mdifferentiable (by simp)
  refine ⟨fun i => b ∘ Prod.map id (ListLeaf.surfaceMap A l i),
    fun i => ⟨h.injective_bicollar.comp (injective_id.prodMap
      (ListLeaf.injective_surfaceMap l i)), fun p => ?_, fun p => ?_,
      fun t y ht => hout i t y ht, ?_⟩, ?_⟩
  · exact IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1)
      (ListLeaf.isLocalDiffeomorph_surfaceMap l i p.2)) (h.isLocalDiffeomorph_bicollar _)
  · exact (preserves_bicollar h _).comp
      ((Manifold.Orientation.preservesAt_id _ p.1).prodMap
        (ListLeaf.preserves_surfaceMap l i p.2) mdifferentiableAt_id (hs i p.2))
      ((h.isLocalDiffeomorph_bicollar _).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMap (hs i p.2))
  · rintro t y ht ⟨w, hw⟩
    exact ht.not_ge (hmem i i t y w hw.symm).1
  · intro i k hik
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [disjoint_left]
    · rintro _ ⟨w, rfl⟩ ⟨w', hw⟩
      obtain ⟨j, -, hj⟩ := ListLeaf.existsUnique_mem_range N l (ListLeaf.map N l i w)
      exact hik ((hj i ⟨w, rfl⟩).trans (hj k ⟨w', h.injective_left hw⟩).symm)
    · rintro _ ⟨w, rfl⟩ ⟨p, hp⟩
      exact hik (hmem i k p.1 p.2 w hp).2.symm
    · rintro _ ⟨p, rfl⟩ ⟨w, hw⟩
      exact hik (hmem k i p.1 p.2 w hw.symm).2
    · rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      exact hik (ListLeaf.eq_of_surfaceMap_eq
        (congrArg Prod.snd (h.injective_bicollar hq)).symm)

/-- **Transport to another closed bordism** by an oriented diffeomorphism keeping the weight. -/
theorem isGluing_of_equiv_closed {S : BordismB.ExtendedSurface}
    {W₁ : ExtendedBordismB BordismB.ExtendedSurface.empty S}
    {W₂ : ExtendedBordismB S BordismB.ExtendedSurface.empty}
    {Y Y' : ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty}
    {i₁ : W₁.toBordismB.carrier → Y.toBordismB.carrier}
    {i₂ : W₂.toBordismB.carrier → Y.toBordismB.carrier} (hY : W₁.IsGluing W₂ Y i₁ i₂)
    (Φ : Y.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Y'.toBordismB.carrier)
    (hΦ : Y.toBordismB.orientation.Preserves Y'.toBordismB.orientation Φ)
    (hw : Y'.weight = Y.weight) : W₁.IsGluing W₂ Y' (Φ ∘ i₁) (Φ ∘ i₂) := by
  obtain ⟨β, hβ, hY'⟩ := hY.2
  exact ⟨hY.1.of_equiv_target Φ hΦ
    ⟨1, one_pos, fun p _ =>
      isEmptyElim (α := BordismB.ExtendedSurface.empty.surface.carrier) p.2⟩
    ⟨1, one_pos, fun p _ =>
      isEmptyElim (α := BordismB.ExtendedSurface.empty.surface.carrier) p.2⟩, β, hβ, hw.trans hY'⟩

end FieldTheoryResults.Orbifold

end
