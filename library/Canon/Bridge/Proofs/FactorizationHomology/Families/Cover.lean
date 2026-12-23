/-
Surfaces covered by disjoint embedded surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SmoothDiscs

/-!
# Covers by disjoint images

When the images of morphisms `c i : D i ⟶ K` of oriented surfaces are disjoint and cover `K`, the
morphisms out of `K` are the families of morphisms out of the `D i` with disjoint images,
continuously in a parameter.

* `FactorizationHomology.Bridge.IsCover`, `IsCover.hom_ext`, `IsCover.exists_glue`,
  `IsCover.continuous_of_comp`.
-/

universe u

open CategoryTheory Topology Set
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open Surface

/-- The images of the morphisms are disjoint and cover the target. -/
structure IsCover {ι : Type*} {D : ι → Surface.{u} false} {K : Surface.{u} false}
    (c : ∀ i, D i ⟶ K) : Prop where
  /-- The images are disjoint. -/
  disjoint : Pairwise fun i j =>
    Disjoint (range (Hom.toContinuousMap (c i))) (range (Hom.toContinuousMap (c j)))
  /-- The images cover. -/
  exists_eq : ∀ y : K, ∃ i x, Hom.toContinuousMap (c i) x = y

namespace IsCover

variable {ι : Type*} {D : ι → Surface.{u} false} {K M : Surface.{u} false} {c : ∀ i, D i ⟶ K}

theorem eq_of_eq (h : IsCover c) {i j : ι} {x : D i} {x' : D j}
    (e : Hom.toContinuousMap (c i) x = Hom.toContinuousMap (c j) x') : i = j := by
  by_contra hij
  exact disjoint_left.1 (h.disjoint hij) ⟨x, rfl⟩ ⟨x', e.symm⟩

/-- Morphisms out of a covered surface are determined by their composites. -/
theorem hom_ext (h : IsCover c) {f g : K ⟶ M} (e : ∀ i, c i ≫ f = c i ≫ g) : f = g :=
  Subtype.ext (ContinuousMap.ext fun y => by
    obtain ⟨i, x, rfl⟩ := h.exists_eq y
    exact congrArg (fun φ => Hom.toContinuousMap φ x) (e i))

/-- Morphisms with disjoint images glue to a morphism out of the covered surface. -/
theorem exists_glue (h : IsCover c) (g : ∀ i, D i ⟶ M)
    (hg : Pairwise fun i j =>
      Disjoint (range (Hom.toContinuousMap (g i))) (range (Hom.toContinuousMap (g j)))) :
    ∃ e : K ⟶ M, ∀ i, c i ≫ e = g i := by
  choose idx pt hpt using h.exists_eq
  let e₀ : K → M := fun y => Hom.toContinuousMap (g (idx y)) (pt y)
  have he₀ : ∀ i x, e₀ (Hom.toContinuousMap (c i) x) = Hom.toContinuousMap (g i) x := fun i x => by
    have hi := h.eq_of_eq (hpt (Hom.toContinuousMap (c i) x))
    have key : ∀ (j : ι) (z : D j), j = i →
        Hom.toContinuousMap (c j) z = Hom.toContinuousMap (c i) x →
          Hom.toContinuousMap (g j) z = Hom.toContinuousMap (g i) x := by
      rintro j z rfl hz
      rw [Hom.injective (c j) hz]
    exact key _ _ hi (hpt _)
  have hnear : ∀ (i : ι) (x : D i), e₀ =ᶠ[𝓝 (Hom.toContinuousMap (c i) x)]
      Hom.toContinuousMap (g i) ∘ ((Hom.isEmbedding (c i)).2 x).localInverse := fun i x => by
    have hd := (Hom.isEmbedding (c i)).2 x
    filter_upwards [hd.localInverse.open_source.mem_nhds hd.localInverse_mem_source] with y hy
    exact (congrArg e₀ (hd.localInverse_right_inv hy)).symm.trans (he₀ i _)
  have hcont : Continuous e₀ := continuous_iff_continuousAt.2 fun y => by
    obtain ⟨i, x, rfl⟩ := h.exists_eq y
    refine ContinuousAt.congr ?_ (hnear i x).symm
    exact (Hom.toContinuousMap (g i)).continuous.continuousAt.comp
      ((Hom.isEmbedding (c i)).2 x |>.localInverse_mdifferentiableAt (by simp)).continuousAt
  have hemb : IsEmbedding K M ⟨e₀, hcont⟩ := by
    refine ⟨fun y y' hyy' => ?_, fun y => ?_⟩
    · obtain ⟨i, x, rfl⟩ := h.exists_eq y
      obtain ⟨j, x', rfl⟩ := h.exists_eq y'
      change e₀ _ = e₀ _ at hyy'
      rw [he₀, he₀] at hyy'
      by_cases hij : i = j
      · subst hij
        rw [Hom.injective (g i) hyy']
      · exact absurd ⟨x', hyy'.symm⟩ (disjoint_left.1 (hg hij) ⟨x, rfl⟩)
    · obtain ⟨i, x, rfl⟩ := h.exists_eq y
      have hd := (Hom.isEmbedding (c i)).2 x
      refine isLocalDiffeomorphAt_congr ?_ (hnear i x).symm
      have hx : hd.localInverse (Hom.toContinuousMap (c i) x) = x :=
        hd.localInverse_left_inv hd.localInverse_mem_target
      exact hd.localInverse_isLocalDiffeomorphAt.comp M.corners M
        (hx.symm ▸ (Hom.isEmbedding (g i)).2 x)
  refine ⟨(⟨⟨e₀, hcont⟩, hemb, fun y => ?_⟩ : OrientedEmbedding K M), fun i =>
    Subtype.ext (ContinuousMap.ext (he₀ i))⟩
  obtain ⟨i, x, rfl⟩ := h.exists_eq y
  have hd := (Hom.isEmbedding (c i)).2 x
  have hx : hd.localInverse (Hom.toContinuousMap (c i) x) = x :=
    hd.localInverse_left_inv hd.localInverse_mem_target
  have h₁ : (D i).orientation.PreservesAt (D i).orientation
      (hd.localInverse ∘ Hom.toContinuousMap (c i)) x :=
    (Manifold.Orientation.preservesAt_id _ x).congr_of_eventuallyEq
      hd.localInverse_eventuallyEq_left.symm
  have h₂ : K.orientation.PreservesAt (D i).orientation hd.localInverse
      (Hom.toContinuousMap (c i) x) :=
    ((c i).2.2 x).of_comp_right h₁ (hd.localInverse_mdifferentiableAt (by simp))
      ((Hom.isEmbedding (c i)).mdifferentiableAt _)
  refine (Manifold.Orientation.PreservesAt.comp (f := hd.localInverse)
    (g := Hom.toContinuousMap (g i)) (hx.symm ▸ (g i).2.2 x) h₂
    (hx.symm ▸ (Hom.isEmbedding (g i)).mdifferentiableAt x)
    (hd.localInverse_mdifferentiableAt (by simp))).congr_of_eventuallyEq (hnear i x).symm

/-- A family of morphisms out of a covered surface is continuous when its composites are. -/
theorem continuous_of_comp (h : IsCover c) {T : Type*} [TopologicalSpace T] (e : T → (K ⟶ M))
    (he : ∀ i, Continuous fun t => c i ≫ e t) : Continuous e := by
  have (i : ι) : LocallyCompactSpace (D i) :=
    Manifold.locallyCompact_of_finiteDimensional (D i).corners
  refine (ContinuousMap.continuous_of_continuous_uncurry (fun t => Hom.toContinuousMap (e t))
    ?_).subtype_mk fun t => (e t).2
  refine continuous_iff_continuousAt.2 fun ⟨t, y⟩ => ?_
  obtain ⟨i, x, rfl⟩ := h.exists_eq y
  let q : T × D i → T × K := Prod.map id (Hom.toContinuousMap (c i))
  have hq : IsOpenEmbedding q := IsOpenEmbedding.id.prodMap (Hom.isOpenEmbedding (c i))
  refine (hq.continuousAt_iff (x := (t, x))).1 ?_
  have hev : Continuous fun p : T × D i => Hom.toContinuousMap (c i ≫ e p.1) p.2 :=
    continuous_eval.comp (((continuous_subtype_val.comp (he i)).comp continuous_fst).prodMk
      continuous_snd)
  exact hev.continuousAt

end IsCover

end FactorizationHomology.Bridge

end
