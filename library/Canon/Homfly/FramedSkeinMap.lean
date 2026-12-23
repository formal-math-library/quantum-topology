/-
Maps of framed HOMFLYPT skeins induced by embeddings.
-/
import Canon.Lemmas.Homfly.FramedSkein.Union

/-!
# Maps of framed HOMFLYPT skeins induced by embeddings

A smooth injective orientation-preserving map induces a linear map of framed HOMFLYPT skeins,
and two such maps with disjoint ranges induce a bilinear map: the disjoint union of the images.
Stacking and the action of the skein of a boundary surface are of the second kind.

## Main definitions

* `Homfly.FramedSkein.map`: the map induced by one embedding.
* `Homfly.FramedSkein.pushUnion`: the bilinear map induced by two embeddings with disjoint ranges.
-/


noncomputable section

namespace Homfly.FramedSkein

open scoped Manifold ContDiff
open Set Function
open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁]
  [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  {o : Manifold.Orientation I M} {o₁ : Manifold.Orientation I₁ M₁}
  {o' : Manifold.Orientation I' N} {R : Type*} [CommRing R] (a z δ : R)

/-- The linear map which sends the class of a link `b` to the class of its image under `j`
together with the fixed family of bands `c`, which misses the range of `j`. -/
def besideBands {j : M → N} (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) {m : ℕ} {c : Fin m → ℝ × ℝ → N} (hc : IsBandFamily I' c)
    (hdisj : Disjoint (range j) (bandSet c)) :
    FramedSkein o a z δ →ₗ[R] FramedSkein o' a z δ :=
  lift
    (Quotient.lift
      (fun L : OrientedFramedLink I M =>
        mk o' a z δ (Fin.append (fun i p => j (L.2.1 i p)) c)
          (L.2.2.comp_append hj hinj ho hc hdisj).1)
      fun _ _ h => mk_congr o' a z δ
        (OrientedFramedLink.Isotopic.mk_comp_append h hj hinj ho hc hdisj))
    (fun _ _ _ _ _ _ _ _ h => mk_triple _ _ _ (h.comp_append hj hinj ho hc hdisj))
    (fun n b k u hb hu h => by
      have h1 := h.comp_append hj hinj ho hc hdisj
      refine Eq.trans (mk_congr o' a z δ (OrientedLinkClass.mk_eq_of_reindex _ h1.2.1
        (Equiv.refl _) fun i => ?_)) (mk_twist h1.1 h1.2.1 h1)
      show Fin.append (fun i p => j (update b k u i p)) c i = _
      rw [← update_comp_left j b k u, append_update_left]
      rfl)
    (fun n b φ hb hb' hφ hd => by
      have hd' : Disjoint ((j ∘ φ) '' standardBall)
          (bandSet (Fin.append (fun i p => j (b i p)) c)) := by
        rw [(hb.comp_append hj hinj ho hc hdisj).2, image_comp, disjoint_union_right]
        exact ⟨(disjoint_image_iff hinj).2 hd, hdisj.mono_left (image_subset_range _ _)⟩
      have h0 := (hb'.comp_append hj hinj ho hc hdisj).1
      rw [comp_append_bands j b (circleBand φ)] at h0
      have h1 : IsBandFamily I'
          (Fin.append (Fin.append (fun i p => j (b i p)) c) (circleBand (j ∘ φ))) := by
        have hX := hb'.comp_of_preserves hj hinj ho
        rw [comp_append_bands j b (circleBand φ)] at hX
        exact (hb.comp_append hj hinj ho hc hdisj).1.append hX.of_append_right
          (hd'.symm.mono_right (bandSet_circleBand_subset (j ∘ φ)))
      refine Eq.trans (mk_congr o' a z δ ?_) (mk_circle (o := o') _ h1 (hφ.comp hj hinj ho) hd')
      refine Eq.trans ?_ (OrientedLinkClass.mk_append_right_comm h0 h1)
      exact OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => by
        simp only [Equiv.refl_apply, comp_append_bands j b (circleBand φ)])

/-- The value of `Homfly.FramedSkein.besideBands` on the class of a link. -/
theorem besideBands_mk {j : M → N} (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) {m : ℕ} {c : Fin m → ℝ × ℝ → N} (hc : IsBandFamily I' c)
    (hdisj : Disjoint (range j) (bandSet c)) {n : ℕ} (b : Fin n → ℝ × ℝ → M)
    (hb : IsBandFamily I b) :
    besideBands a z δ hj hinj ho hc hdisj (mk o a z δ b hb) =
      mk o' a z δ (Fin.append (fun i p => j (b i p)) c) (hb.comp_append hj hinj ho hc hdisj).1 :=
  lift_mk _ _ _ _ b hb

/-- The linear map of framed HOMFLYPT skeins induced by a smooth injective orientation-preserving
map `j`: the class of a link goes to the class of its image.

See more: morton-samuelson-homflypt-skein-algebra p.9
Convention: an oriented embedding is a smooth injective map whose differentials preserve the orientations.
-/
def map {j : M → N} (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j) :
    FramedSkein o a z δ →ₗ[R] FramedSkein o' a z δ :=
  besideBands a z δ hj hinj ho (c := Fin.elim0) (IsBandFamily.of_fin_zero _)
    (Set.disjoint_left.2 fun _ _ ⟨i, _⟩ => i.elim0)

/-- The map induced by `j` sends the class of a link to the class of its image. -/
theorem map_mk {j : M → N} (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) {n : ℕ} (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b) :
    map a z δ hj hinj ho (mk o a z δ b hb) =
      mk o' a z δ (fun i p => j (b i p)) (hb.comp_of_preserves hj hinj ho) :=
  (besideBands_mk ..).trans <| mk_congr o' a z δ <|
    OrientedLinkClass.mk_eq_of_reindex _ _ (finCongr (Nat.add_zero n)) fun i => by
      induction i using Fin.addCases with
      | left i => rw [Fin.append_left]; rfl
      | right i => exact i.elim0

omit [TopologicalSpace M] [TopologicalSpace M₁] [TopologicalSpace N] [T2Space N] in
/-- The image of a family of bands under a map misses the range of a map with disjoint range. -/
theorem disjoint_range_bandSet {j : M → N} {j' : M₁ → N} (hd : Disjoint (range j) (range j'))
    {n : ℕ} (b : Fin n → ℝ × ℝ → M₁) : Disjoint (range j) (bandSet fun i p => j' (b i p)) := by
  rw [bandSet_comp]
  exact hd.mono_right (image_subset_range _ _)

variable {j : M → N} (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j)
  {j' : M₁ → N} (hj' : ContMDiff I₁ I' ∞ j') (hinj' : Injective j')
  (ho' : o₁.Preserves o' j') (hd : Disjoint (range j) (range j'))

/-- The union with the image of a link, as a function of the class of that link. -/
def unionFun (c : OrientedLinkClass I₁ M₁) :
    FramedSkein o a z δ →ₗ[R] FramedSkein o' a z δ :=
  Quotient.lift
    (fun L : OrientedFramedLink I₁ M₁ => besideBands a z δ hj hinj ho
      (L.2.2.comp_of_preserves hj' hinj' ho') (disjoint_range_bandSet hd L.2.1))
    (fun L L' h => hom_ext fun n b hb => by
      rw [besideBands_mk, besideBands_mk]
      refine mk_congr o' a z δ ?_
      rw [OrientedLinkClass.mk_append_comm _ (L.2.2.comp_append hj' hinj' ho'
          (hb.comp_of_preserves hj hinj ho) (disjoint_range_bandSet hd.symm b)).1,
        OrientedFramedLink.Isotopic.mk_comp_append h hj' hinj' ho'
          (hb.comp_of_preserves hj hinj ho) (disjoint_range_bandSet hd.symm b),
        OrientedLinkClass.mk_append_comm]) c

/-- The union of the images under `j` and `j'`, read from the second factor. -/
theorem unionFun_mk {n n' : ℕ} (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b)
    (b' : Fin n' → ℝ × ℝ → M₁) (hb' : IsBandFamily I₁ b') :
    unionFun a z δ hj hinj ho hj' hinj' ho' hd (OrientedLinkClass.mk b' hb')
        (mk o a z δ b hb) =
      besideBands a z δ hj' hinj' ho' (hb.comp_of_preserves hj hinj ho)
        (disjoint_range_bandSet hd.symm b) (mk o₁ a z δ b' hb') := by
  show besideBands a z δ hj hinj ho (hb'.comp_of_preserves hj' hinj' ho')
    (disjoint_range_bandSet hd b') (mk o a z δ b hb) = _
  rw [besideBands_mk, besideBands_mk]
  exact mk_congr o' a z δ (OrientedLinkClass.mk_append_comm _ _)

/-- The bilinear map of framed HOMFLYPT skeins induced by two smooth injective
orientation-preserving maps with disjoint ranges: the classes of two links go to the class of
the union of their images. -/
def pushUnion :
    FramedSkein o a z δ →ₗ[R] FramedSkein o₁ a z δ →ₗ[R] FramedSkein o' a z δ :=
  (lift (unionFun a z δ hj hinj ho hj' hinj' ho' hd)
    (fun _ _ _ _ _ hp hm hz h => hom_ext fun _ b hb => by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, unionFun_mk _ _ _ _ _ _ _ _ _ _ b hb]
      rw [← map_sub, ← map_smul, mk_triple hp hm hz h])
    (fun _ _ _ _ hc hc' h => hom_ext fun _ b hb => by
      simp only [LinearMap.smul_apply, unionFun_mk _ _ _ _ _ _ _ _ _ _ b hb]
      rw [← map_smul, mk_twist hc hc' h])
    (fun _ _ _ hc hc' hφ hdφ => hom_ext fun _ b hb => by
      simp only [LinearMap.smul_apply, unionFun_mk _ _ _ _ _ _ _ _ _ _ b hb]
      rw [← map_smul, mk_circle hc hc' hφ hdφ])).flip

/-- The value of the bilinear map on the classes of two links. -/
theorem pushUnion_mk {n n' : ℕ} (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b)
    (b' : Fin n' → ℝ × ℝ → M₁) (hb' : IsBandFamily I₁ b') :
    pushUnion a z δ hj hinj ho hj' hinj' ho' hd (mk o a z δ b hb) (mk o₁ a z δ b' hb') =
      mk o' a z δ (Fin.append (fun i p => j (b i p)) fun i p => j' (b' i p))
        (hb.comp_append hj hinj ho (hb'.comp_of_preserves hj' hinj' ho')
          (disjoint_range_bandSet hd b')).1 := by
  rw [pushUnion, LinearMap.flip_apply, lift_mk]
  exact besideBands_mk a z δ hj hinj ho (hb'.comp_of_preserves hj' hinj' ho')
    (disjoint_range_bandSet hd b') b hb

end Homfly.FramedSkein
